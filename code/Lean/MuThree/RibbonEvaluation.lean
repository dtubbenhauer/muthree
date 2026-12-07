import MuThree.RibbonSlicing
import MuThree.BinaryGeometryFragmentGraphs
import MuThree.DiagramCensus

/-! The A₂ spider evaluated in an arbitrary planar exterior. A cut changes
only the presentation of the closed drawing. A local reduction can be
substituted in any exterior, and an eight-port state may be joined to any
piece by matching the equally numbered ports. The laws are uniform in
the diagrams. They do not name a binary rail, cap, transfer entry or
degree. The derivations carry both smoothings of every square. -/
namespace MuThree.RibbonEvaluation
open Double Double.Diagram Double.Fragments RibbonSlicing
open BinaryGeometry.FragmentGraphs (DartIso)

abbrev Panel := Nat×Graph
abbrev Coeff := Int→Nat

def panel (s : Slab L) : Panel := (s.east,s.graph)

def SamePieces : List Panel→List Panel→Nat→Prop
  | [],[],_ => True
  | a::ats,b::bts,west => a.1=b.1 ∧ Nonempty (DartIso (west+a.1) a.2 b.2) ∧ SamePieces ats bts a.1
  | _,_,_ => False

def basisGraph (b : Nat) (s : State) : Graph := if b=0 then #[] else states[s.val]!

/-- A successful gluing and skein derivation, including scalar circles
created while joining the eight cut ends. -/
structure JoinProof (s : State) (g : Graph) (b : Nat) (t : Table) : Prop where
  certificate : ∃ h k u, plug states[s.val]! g b=some (h,k) ∧ Derivation b h u ∧ t=circles u k

theorem joinProof_of_success {s g b t} (h : plugBracket s g b=some t) : JoinProof s g b t := by
  unfold plugBracket at h
  cases glued : plug states[s.val]! g b with
  | none => simp [glued] at h
  | some pair =>
    obtain ⟨a,k⟩:=pair
    cases done_ : bracket b a with
    | none => simp [glued,done_] at h
    | some u => exact ⟨a,k,u,glued,bracket_derivation done_,by simpa [glued,done_] using h.symm⟩

/-- The general gluing law, port-fixed isotopy and linear skein relations
of the Kuperberg spider, stated for coefficient families. `closed` is
indexed by the actual edge involution and vertex rotation. -/
structure Laws where
  closed {D : Type} : (D→D)→(D→D)→Coeff
  evaluate : List Panel→Coeff
  cut {D L : Type} {edge cycle : D→D} {id : D→L} {ss} (h : Cut edge cycle id ss) :
    closed edge cycle=evaluate (ss.map panel)
  relabel {xs ys} : SamePieces xs ys 0 → evaluate xs=evaluate ys
  reduce {b g t} (tail : List Panel) : Derivation b g t →
    evaluate ((b,g)::tail)=contract (rowOf t) (fun j=>evaluate ((b,basisGraph b j)::tail))
  join {b s g t} (tail : List Panel) : JoinProof s g b t →
    evaluate ((8,basisGraph 8 s)::(b,g)::tail)=contract (rowOf t) (fun j=>evaluate ((b,basisGraph b j)::tail))
  empty : evaluate [(0,#[])]=(fun d=>if d=0 then 1 else 0)

end MuThree.RibbonEvaluation
