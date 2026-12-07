import MuThree.BinaryGeometryIntegralStages
import MuThree.PrismAssembly

/-! The Kuperberg digon rule is applied once per real matched gray pair.
An arbitrary family of disjoint ordered edge slots is expanded by replacing
an edge by two trivalent vertices joined by two parallel edges. Orders at
the two new vertices are opposite; the two parallel edges bound a digon.
The actual mixed-closure half-edge partner agrees with this generic patch.
-/
namespace MuThree.BinaryGeometry.DigonLaw
open BinaryRail MuThree.BinaryGeometry.Cells MuThree.BinaryGeometry.Web MuThree.BinaryGeometry.Disk
open MuThree.BinaryGeometry.PrismFold MuThree.BinaryGeometry.PrismCut MuThree.BinaryGeometry.PrismEvaluation
open MuThree.BinaryGeometry.FoamSites MuThree.BinaryGeometry.MixedClosure MuThree.BinaryGeometry.Matching
open MuThree.BinaryGeometry.MarkedCensus MuThree.BinaryGeometry.Perimeters MuThree.PrismRungs MuThree.Prisms

structure Pattern (H A : Type) where
  base : Graph H
  site : H×Port → Option (A×Bool)
  port : A×Bool → H×Port
  decode (x) : site (port x)=some x
  encode (h x) : site h=some x → port x=h
  ends (x : A) (b : Bool) : base.partner (port (x,b))=port (x,!b)
  live (x) : base.live (port x).1=true

def member (b : Bool) : Branch → Port
  | .exterior => .across
  | .middle => if b then .forward else .backward
  | .pendant => if b then .backward else .forward

def arcType (b : Bool) : Port → Branch
  | .across => .exterior
  | .forward => if b then .middle else .pendant
  | .backward => if b then .pendant else .middle

/-- At x the original boundary makes exterior → middle → pendant turns;
at y it makes middle → exterior → pendant turns. After closure one face
therefore alternates between the two middle/pendant branches. -/
theorem rotation_check :
    turn (member false .middle)=member false .pendant ∧ turn (member true .pendant)=member true .middle ∧
    turn (member false .exterior)=member false .middle ∧ turn (member true .middle)=member true .exterior := by decide

abbrev PatchHub (H A : Type) := Sum H (A×Bool)

noncomputable def patch (P : Pattern H A) (xs : List A) : Graph (PatchHub H A) := by
  classical
  exact {
    live := fun h => match h with | .inl i => P.base.live i | .inr (x,_) => decide (x∈xs)
    partner := fun h => match h with
      | (.inl i,k) => match P.site (i,k) with
        | some (x,b) => if x∈xs then (.inr (x,b),.across) else (.inl (P.base.partner (i,k)).1,(P.base.partner (i,k)).2)
        | none => (.inl (P.base.partner (i,k)).1,(P.base.partner (i,k)).2)
      | (.inr (x,b),k) => match arcType b k with
        | .exterior => (.inl (P.port (x,b)).1,(P.port (x,b)).2)
        | .middle => (.inr (x,!b),member (!b) .middle)
        | .pendant => (.inr (x,!b),member (!b) .pendant) }

structure Relabel (g : Graph H) (k : Graph K) where
  embed : H→K
  injective (u v) : embed u=embed v → u=v
  live u : k.live (embed u)=g.live u
  covers v : k.live v=true → ∃u, embed u=v
  edges (h : H×Port) : g.live h.1=true → k.partner (embed h.1,h.2)=(embed (g.partner h).1,(g.partner h).2)

def empty_patch (P : Pattern H A) : Relabel P.base (patch P []) where
  embed := Sum.inl
  injective _ _ h := Sum.inl.inj h
  live _ := rfl
  covers v h := by cases v with | inl i => exact ⟨i,rfl⟩ | inr i => simp [patch] at h
  edges h _ := by obtain ⟨u,k⟩ := h; cases e : P.site (u,k) <;> simp [patch,e]

/-- Relabeling of living half-edges and the local digon identity on arbitrary
closed planar inputs with disjoint edge sites. No binary bracket is specified. -/
structure Rules {S : Spider} (E : PlanarEvaluation S) where
  labels {H K : Type} (g : Graph H) (k : Graph K) (e : Relabel g k) : E.bracket g=E.bracket k
  digon {H A : Type} (P : Pattern H A) (xs : List A) (a : A) (fresh : a∉xs) :
    E.bracket (patch P (a::xs))=WebMu.Laurent.mul MuThree.Prisms.two (E.bracket (patch P xs))

def core (p : Layout) : Graph (Hub p) := ⟨fun _ => true,(sewn (binary p)).partner⟩

def asEnd : Bool→End | false => .left | true => .right
def fromEnd : End→Bool | .left => false | .right => true

def basePattern (p : Layout) : Pattern (Hub p) (MarkedCorner p) where
  base := core p
  site h := (cornerAt p h).map (fun l => (l.1,fromEnd l.2))
  port x := outerPort p (x.1,asEnd x.2)
  decode x := by obtain ⟨x,b⟩ := x; cases b <;> simp [find_outer,fromEnd,asEnd]
  encode h x e := by
    cases eq : cornerAt p h with
    | none => simp [eq] at e
    | some l =>
      rcases l with ⟨v,b⟩; simp only [eq,Option.map_some,Option.some.injEq] at e
      subst x; cases b <;> exact recover_outer p h _ eq
  ends x b := by cases b with | false => exact opposite_ports p (x,.left) | true => exact opposite_ports p (x,.right)
  live _ := rfl

private theorem lift_inj (p : Layout) (a b : Hub p) (h : liftHub (binary p) a=liftHub _ b) : a=b := by
  cases a <;> cases b <;> simp [liftHub] at h <;> first | contradiction | congr 1; exact Subtype.ext h | subst_vars;rfl

def live_core (w : List Move) : Relabel (core (ofWord w)) (forest (ofWord w) (joins w)) where
  embed := liftHub _
  injective := lift_inj _
  live d := by cases d with | inside => rfl | rim x => simp [core,forest,liftHub,all_glued,x.property]
  covers b hv := by
    apply (surviving_hubs (binary (ofWord w)) b).mpr
    cases b with
    | inner => trivial
    | outer s => simpa [forest,all_glued] using hv
  edges h _ := full_partner w h

def physicalFlag (p : Layout) (h : MixedFlag p) : PatchHub (Hub p) (MarkedCorner p) × Port :=
  match h with
  | .core (d,k) => (.inl d,k)
  | .inserted (x,b) t => (.inr (x,fromEnd b),member (fromEnd b) t)

theorem coincides (w : List Move) (h : MixedFlag (ofWord w)) :
    (patch (basePattern (ofWord w)) (markedRoster w).items).partner (physicalFlag _ h) =
      physicalFlag _ (closedPartner _ matching h) := by
  let p := ofWord w
  cases h with
  | core s =>
    obtain ⟨d,k⟩ := s
    cases eq : cornerAt p (d,k) with
    | none => simp [physicalFlag,closedPartner,basePattern,patch,p,core] at eq ⊢; rw [eq]; rfl
    | some l =>
      obtain ⟨v,b⟩ := l
      change _=physicalFlag p (closedPartner p matching (.core (d,k)))
      simp only [physicalFlag,patch,basePattern,closedPartner,show cornerAt (ofWord w) (d,k)=some (v,b) from eq,Option.map_some]
      simp [(markedRoster w).full,member,eq]
  | inserted l t =>
    obtain ⟨x,b⟩ := l
    cases b <;> cases t <;> rfl

theorem roster_count (w : List Move) : (markedRoster w).items.length=12+5*w.count .A+3*w.count .D := by
  classical
  obtain ⟨xs,nd,len,full⟩ := marked_corner_census w
  have e := Nat.le_antisymm (Robert.length_subset _ xs (markedRoster w).distinct (fun z _ => full z))
    (Robert.length_subset xs _ nd (fun z _ => (markedRoster w).full z))
  exact e.trans len

theorem mixed_at_top (S : Spider) (E : PlanarEvaluation S) (D : Rules E) (w : List Move) :
    let p := ofWord w
    Monic (E.bracket (patch (basePattern p) (markedRoster w).items)) (2*(12+5*(w.count .A:Int)+3*(w.count .D:Int))) := by
  let p := ofWord w
  have first := binary_core_monic S E w
  rw [←D.labels (core p) _ (live_core w),D.labels (core p) _ (empty_patch (basePattern p))] at first
  have fold (xs : List (MarkedCorner p)) (nd : xs.Nodup) : Monic (E.bracket (patch (basePattern p) xs))
      ((12+5*(w.count .A:Int)+3*(w.count .D:Int))+(xs.length:Int)) := by
    induction xs with
    | nil => simpa using first
    | cons x xs ih =>
      rw [D.digon _ _ _ (List.nodup_cons.mp nd).1]
      have two_top : Monic MuThree.Prisms.two 1 := by simp [Monic,Bounded,MuThree.Prisms.two,WebMu.Laurent.coeff]
      have result' := monic_mul two_top (ih (List.nodup_cons.mp nd).2)
      apply Eq.mp (congrArg (Monic _) _) result'
      simp; omega
  have result := fold _ (markedRoster w).distinct
  rw [roster_count] at result
  apply Eq.mp (congrArg (Monic _) _) result
  simp;omega

end MuThree.BinaryGeometry.DigonLaw
