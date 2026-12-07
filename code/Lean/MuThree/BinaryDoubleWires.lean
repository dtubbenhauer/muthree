import MuThree.BinaryHubCoordinates

/-! A port at a cut carries a specific physical half-edge name. The left
end of the receiving fragment is a continuation stub for that same half-edge.
The two bottom strands of every A are transparent. -/
namespace MuThree.BinaryGeometry.DoubleWires
open BinaryRail Cells Disk Web Numbering Incidence MarkedCensus PhysicalMinimal
open Schedule Traversal Pieces FragmentStars FragmentGraphs
open FoamSites MixedClosure Doubled Matching DigonLaw

inductive Atom where
  | hub (edge : Name) (bank : Bool) (port : Port)
  | corner (site : FreeKey) (side : Bool) (port : Branch)
  deriving DecidableEq

noncomputable def atom (p : Layout) : MixedFlag p → Atom
  | .core (d,k) => .hub (Sectors.stored p d).1 (Sectors.stored p d).2 k
  | .inserted (x,b) k => .corner (nameOf p x.val).val (fromEnd b) k

theorem atom_injective (p : Layout) {a b : MixedFlag p} (eq : atom p a=atom p b) : a=b := by
  cases a <;> cases b <;> simp [atom] at eq
  · rename_i s t
    rcases s with ⟨x,k⟩;rcases t with ⟨y,l⟩
    have d : x=y := HubCoordinates.stored_inj p (Prod.ext eq.1 eq.2.1)
    have kl : k=l := eq.2.2
    rw [d,kl]
  · rename_i l k m j
    rcases l with ⟨x,b⟩;rcases m with ⟨y,c⟩
    have v : nameOf p x.val=nameOf p y.val := Subtype.ext eq.1
    have g : x=y := Subtype.ext ((named_inverse p x.val).symm.trans ((congrArg (exposedKey p) v).trans (named_inverse p y.val)))
    have bc : b=c := by cases b <;> cases c <;> simp_all [fromEnd]
    rw [g,bc,eq.2.2]

def wirePort (bank : Bool) : Port := if bank then .forward else .backward

def rail (c : Cursor) (upper : Bool) := if upper then Name.free (.top c.1 c.2) else .free (.bottom c.1 false)

def wire (c : Cursor) (row : Nat) : Atom :=
  .hub (rail c (decide (2≤row))) (decide (row%2=1)) (wirePort (decide (row%2=1)))

def incoming (p : Layout) : Piece→Cursor
  | .left => (0,0) | .move t => source p t | .right => (p.gaps-1,p.height (p.gaps-1))

def outgoing : Piece→Cursor
  | .left => (0,0) | .move t => target t | .right => (0,0)

def read (p : Layout) (q : Piece) : FragmentGraphs.End→Atom
  | .port east row => wire (if east then outgoing q else incoming p q) row
  | .hub e b k => .hub (rename p q e) b k
  | .corner v b k => .corner ((vertices p q)[v]?.getD (.cap false 0)) b k

theorem east_port (p : Layout) (q : Piece) (u b : Bool) :
    read p q (.port true (strand u b))= .hub (rail (outgoing q) u) b (wirePort b) := by
  cases u <;> cases b <;> rfl

theorem west_port (p : Layout) (q : Piece) (u b : Bool) :
    read p q (.port false (strand u b))= .hub (rail (incoming p q) u) b (wirePort b) := by
  cases u <;> cases b <;> rfl

/-- Every additional stub in westLinks transmits precisely the same named
physical dart. This includes bottom strands passing through arbitrarily
many consecutive A letters. -/
theorem straight (p : Layout) (q : Piece) (x y : FragmentGraphs.End)
    (h : (x,y)∈westLinks (kind q)) : read p q x=read p q y := by
  cases q with
  | left => simp [kind,westLinks] at h
  | right =>
    simp [kind,westLinks] at h
    rcases h with h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> rfl
  | move t =>
    cases t <;> simp [kind,westLinks] at h
    all_goals rcases h with h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> rfl

def atomTurn (sheet : Bool) : Atom→Atom
  | .hub e b k => .hub e b (if sheet then turn (turn k) else turn k)
  | .corner v b k => .corner v b (arcType b (if sheet then turn (turn (member b k)) else turn (member b k)))

theorem actual_turn (p : Layout) (s : Bool) (h : MixedFlag p) :
    atom p (turnSheet p (s,h)).2=atomTurn s (atom p h) := by
  cases h with
  | core a => rcases a with ⟨d,k⟩;cases s <;> rfl
  | inserted l k => rcases l with ⟨x,b⟩;cases b <;> cases s <;> cases k <;> rfl

/-- The finite east-end occurrences have exactly the receiving direction.
Hence replacing a raw east port by its physical name recovers the same corner
link as taking successive signed incident edges on the original polygon. -/
def properPoint (q : Kind) (e : Nat) (b : Bool) (k : Port) :=
  if e=2 ∨ e=3 then decide (k=wirePort b) else true

def pointCheck (q : Kind) := (rows q).all (fun r =>
  r.2.all (fun (e,b) => properPoint q e b .backward && properPoint q e (!b) .forward))

theorem east_directions (q : Kind) : pointCheck q=true := by cases q <;> decide

theorem material_point (p : Layout) (q : Piece) (h : q≠.right) (e : Nat) (b : Bool) (k : Port)
    (good : properPoint (kind q) e b k=true) :
    read p q (point e b k)=.hub (rename p q e) b k := by
  by_cases u : e=2
  · subst e
    have dir : k=wirePort b := by simpa [properPoint] using good
    rw [dir]
    change read p q (.port true (strand true b))=_
    rw [east_port]
    cases q with
    | left => rfl
    | right => contradiction
    | move t => cases t <;> rfl
  · by_cases l : e=3
    · subst e
      have dir : k=wirePort b := by simpa [properPoint] using good
      rw [dir]
      change read p q (.port true (strand false b))=_
      rw [east_port]
      cases q with
      | left => rfl
      | right => contradiction
      | move t => cases t <;> rfl
    · simp [point,u,l,read]

end MuThree.BinaryGeometry.DoubleWires
