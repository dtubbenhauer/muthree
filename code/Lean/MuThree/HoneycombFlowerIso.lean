import MuThree.HoneycombColoringFiber
import MuThree.SmallPairings

/-! A dart-level identification of the axial disk used for §5 colorings
with the literal ribbon flower used to compute the integral retraction.
The numerical array is only a proposed bijection. The checks below read
the primal edges from dual triangles and verify the full matching and
rotations against the one-flower graph, including the selected faces. -/
namespace MuThree.Honeycomb.Patches.FlowerIso
open SmallWebs Double.Diagram

abbrev Dart := Fin 84
def proposed : Array Nat := #[11, 10, 7, 5, 3, 2, 0, 1, 4, 6, 8, 9, 60, 62, 61, 74, 73, 72, 81, 83, 82, 80, 79, 78, 59, 58, 57, 66, 68, 67, 65, 64, 63, 45, 47, 46, 42, 44, 43, 41, 40, 39, 24, 26, 25, 20, 19, 18, 35, 34, 33, 21, 23, 22, 14, 13, 12, 15, 17, 16, 36, 38, 37, 29, 28, 27, 30, 32, 31, 50, 49, 48, 53, 52, 51, 54, 56, 55, 71, 70, 69, 75, 77, 76]
def raw (d : Dart) : Nat := proposed[d.val]!
def leg (p : Terminal) : Dart := ⟨2*p.1.val+(if p.2 then 1 else 0),by have := p.1.isLt; split <;> omega⟩
def legOf (d : Dart) : Terminal := (⟨(d.val/2)%6,by omega⟩,d.val%2=1)
def joint (d : Dart) : Corner := (⟨((d.val-12)/12)%6,by omega⟩,⟨((d.val-12)/3)%4,by omega⟩)
def dir (d : Dart) : Fin 3 := ⟨d.val%3,by omega⟩
def addr (v : Corner) (d : Fin 3) : Dart := ⟨12+12*v.1.val+3*v.2.val+d.val,by have := v.1.isLt; have := v.2.isLt; have := d.isLt; omega⟩
def turn (d : Dart) : Dart := if d.val<12 then d else addr (joint d) (dir d+2)
def axialEdge (d : Dart) : Edge :=
  if d.val<12 then terminal (legOf d) else slot (corner (joint d)) (dir d)

theorem onto_and_injective :
    (∀n : Fin 84, ∃ d, raw d=n.val) ∧ (∀d e,raw d=raw e → d=e) := by native_decide
theorem edges_and_rotation :
    (∀d e, (mate SmallWebs.flower.g (raw d)=raw e) ↔ d≠e ∧ axialEdge d=axialEdge e) ∧
    (∀d,raw (turn d)=rot SmallWebs.flower.b (raw d)) ∧ (∀d,raw d<SmallWebs.flower.b ↔ d.val<12) := by native_decide

def petalSides (i : Fin 6) := (List.finRange 84).filter (fun d =>
  (endpoints (axialEdge d)).1=delta i || (endpoints (axialEdge d)).2=delta i)
def sameSides (i : Fin 6) (walk : List Nat) := (List.finRange 84).all fun d =>
  decide (d∈petalSides i) == (walk.contains (raw d) || walk.contains (mate SmallWebs.flower.g (raw d)))

theorem selected_petals : (∀i : Fin 6, (red SmallWebs.flower).any (sameSides i)=true) ∧
    (red SmallWebs.flower).all (fun w => (List.finRange 6).any (fun i => sameSides i w))=true := by native_decide

theorem retraction_ports : ∀ i : Fin 6, ∀ b : Bool,
    matching SmallWebs.flower (raw (leg (i,b)))=raw (leg (i,!b)) ∧
    periodic (terminal (i,b))=periodic (terminal (i,!b)) := by native_decide

end MuThree.Honeycomb.Patches.FlowerIso
