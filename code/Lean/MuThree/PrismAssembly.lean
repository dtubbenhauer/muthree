import MuThree.PrismRungs

/-! A periodic sewing operation on four-port boxes with two interior hubs.
A port slot is specified by its bank (left/right) and row (inner/outer).
The operation applies to arbitrary two-hub tangles. The actual half-edge
partner of the polygon prisms is recovered by instantiating each box with
one rung. Thus the value of a prism is obtained by functoriality of local
spider evaluation on a cyclic composition of individual boxes. -/
namespace MuThree.PrismRungs
open BinaryGeometry BinaryGeometry.Web BinaryGeometry.PrismCut
open BinaryGeometry.PrismFold BinaryGeometry.PrismEvaluation WebMu WebMu.Laurent Prisms

abbrev Socket := Bool × Bool
abbrev LocalFlag := Bool × Port

structure Box where
  partner : LocalFlag → Sum LocalFlag Socket
  socket : Socket → LocalFlag

def rungBox : Box where
  partner
    | (row,.across) => .inl (!row,.across)
    | (row,.forward) => .inr (!row,row)
    | (row,.backward) => .inr (row,row)
  socket
    | (bank,row) => (row,if bank != row then .forward else .backward)

def hub (row : Bool) (i : I) : Band I := if row then .outer i else .inner i
def place : Band I → Bool × I | .inner i => (false,i) | .outer i => (true,i)

def cyclic {I : Type} (c : Disk.Cells I) (boxes : I → Box) : Graph (Band I) where
  live _ := true
  partner h :=
    let (row,i) := place h.1
    match (boxes i).partner (row,h.2) with
    | .inl (r,k) => (hub r i,k)
    | .inr (bank,r) =>
      let j := if bank then c.next i else c.prev i
      let (t,k) := (boxes j).socket (!bank,r)
      (hub t j,k)

theorem physical_prisms {I : Type} (c : Disk.Cells I) :
    cyclic c (fun _ => rungBox) = disjointPrisms c := by
  apply Graph.ext
  · rfl
  · funext h
    obtain ⟨a,k⟩ := h
    cases a <;> cases k <;> rfl

/-- The actual stack for a row of arbitrary admissible boxes, read from
socket 0, with alternating signs. -/
def read (S : Spider) (left : Box → S.Hom S.x S.y) (right : Box → S.Hom S.y S.x)
    (tile : Nat → Box) : Nat → S.Hom S.x S.x
  | 0 => S.id S.x
  | n+1 => S.comp (S.comp (right (tile (2*n+1))) (left (tile (2*n)))) (read S left right tile n)

private theorem power_commutes (S : Spider) (n : Nat) :
    S.comp (S.comp S.s S.r) (stack S n)=S.comp (stack S n) (S.comp S.s S.r) := by
  induction n with
  | zero => rw [stack,S.comp_id,S.id_comp]
  | succ n ih =>
    change S.comp (S.comp S.s S.r) (S.comp (stack S n) (S.comp S.s S.r))=_
    rw [←S.assoc,ih]
    rfl

theorem read_rungs (S : Spider) (left : Box → S.Hom S.x S.y) (right : Box → S.Hom S.y S.x)
    (h : left rungBox=S.r) (k : right rungBox=S.s) (n : Nat) :
    read S left right (fun _ => rungBox) n=stack S n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [read,ih,h,k,power_commutes,stack]

/-- Spider functoriality on arbitrary admitted four-port boxes, disjoint
unions and closed traces. The last field is the tripod (one-dimensional
three-equal-sign invariant) rule on separated trivalent vertices.
No external input here states a prism value or a prism recurrence. -/
structure PlanarEvaluation (S : Spider) where
  admits : Box → Prop
  rungAllowed : admits rungBox
  left : Box → S.Hom S.x S.y
  right : Box → S.Hom S.y S.x
  rungLeft : left rungBox=S.r
  rungRight : right rungBox=S.s
  bracket {H : Type} : Graph H → Laurent
  cyclic_trace {I : Type} (c : Disk.Cells I) (r : Roster I c) (tile : r.F → Nat → Box)
      (allowed : ∀f∈r.cells, ∀ k, k<6+2*r.excess f → admits (tile f k)) :
    bracket (cyclic c (fun i => tile (r.cell i) (r.pos i))) =
    (r.cells.map (fun f => S.trace (read S left right (tile f) (3+r.excess f)))).foldr mul one
  tripod {H : Type} [DecidableEq H] (g : Graph H) (a b : H) (h : Appropriate g a b) (d : Int) :
    Monic (bracket g) d → Monic (bracket (joinAt g a b)) (d-3)

theorem product_top {X : Type} (xs : List X) (poly : X → Laurent) (degree : X → Nat)
    (h : ∀x∈xs, Monic (poly x) (degree x)) :
    Monic ((xs.map poly).foldr mul one) (((xs.map degree).sum:Nat):Int) := by
  induction xs with
  | nil => simp [one,monomial,Monic,Bounded,coeff]
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun y hy => h y (by simp [hy]))
    simpa only [List.map_cons,List.foldr_cons,List.sum_cons,Int.natCast_add] using monic_mul a b

def topRules (S : Spider) (E : PlanarEvaluation S) : TopRules where
  Top g d := Monic (E.bracket g) d
  prisms c r := by
    rw [←physical_prisms]
    have eqn := E.cyclic_trace c r (fun _ _ => rungBox) (fun _ _ _ _ => E.rungAllowed)
    rw [eqn]
    apply product_top
    intro f _
    rw [read_rungs S E.left E.right E.rungLeft E.rungRight]
    simpa only [Int.natCast_add,Int.natCast_mul,Int.cast_ofNat_Int] using ring_monic S (r.excess f)
  join := E.tripod

theorem binary_core_monic (S : Spider) (E : PlanarEvaluation S) (w : List BinaryRail.Move) :
  Monic (E.bracket (forest (Cells.ofWord w) (Perimeters.joins w)))
    (12+5*(w.count .A:Int)+3*(w.count .D:Int)) :=
  physical_core_monic (topRules S E) w

end MuThree.PrismRungs
