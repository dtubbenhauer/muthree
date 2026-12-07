import Applications.FlagRibbonDistances
import Applications.FlagEveryCut

/-! Example 4A.1, with the actual unaligned gap of the small flower.
Both input depth traces are checked against the shortest-path metrics.
The two finite arrays are candidate representatives and a distance
potential. Every certificate condition is checked on the rotation graph. -/
noncomputable section
namespace MuThree.Application.FlagBradenDrawing
open FlagDiskDrawing FlagRibbonDistances FlagPhysicalFamily FlagEveryCut
open MuThree.SmallWebs MuThree.FlagLabels
open FlagMatchingTable

private theorem finiteFlower : FiniteWeb SmallWebs.flower := by constructor <;> native_decide
private abbrev D := Fin SmallWebs.flower.g.size
private abbrev B := smallRibbon SmallWebs.flower finiteFlower
private def representatives : Array ℕ := #[16, 31, 13, 19, 50, 24, 71, 45, 77, 83, 63, 78, 12, 13, 16, 12, 16, 31, 18, 19, 13, 18, 13, 12, 24, 19, 18, 27, 12, 31, 27, 31, 50, 33, 18, 12, 33, 12, 27, 39, 24, 18, 39, 18, 33, 45, 24, 39, 71, 27, 50, 51, 33, 27, 51, 27, 71, 57, 39, 33, 57, 33, 51, 63, 45, 39, 63, 39, 57, 77, 51, 71, 83, 57, 51, 83, 51, 77, 78, 63, 57, 78, 57, 83]
private def potential : Array ℕ := #[2, 3, 1, 0, 4, 1, 4, 2, 4, 4, 3, 4, 2, 1, 2, 2, 2, 3, 1, 0, 1, 1, 1, 2, 1, 0, 1, 3, 2, 3, 3, 3, 4, 2, 1, 2, 2, 2, 3, 2, 1, 1, 2, 1, 2, 2, 1, 2, 4, 3, 4, 3, 2, 3, 3, 3, 4, 3, 2, 2, 3, 2, 3, 3, 2, 2, 3, 2, 3, 4, 3, 4, 4, 3, 3, 4, 3, 4, 4, 3, 3, 4, 3, 4]

private def point (d : D) : D := ⟨representatives[d.val]!%84,by change _<84; omega⟩
private def level (d : D) : ℕ := potential[d.val]!
private def base : D := ⟨3,by decide⟩

set_option maxRecDepth 10000 in
private theorem check : Certificate B base level point 85 := by constructor <;> native_decide

private def before (j : ℕ) : D :=
  let ls:=((SmallWebs.walk SmallWebs.flower 0).filter (·<SmallWebs.flower.b)).reverse
  ⟨(ls[((1+j)%12)%ls.length]?.getD 0)%SmallWebs.flower.g.size,Nat.mod_lt _ finiteFlower.nonempty⟩

private theorem origin : before 0=base := by native_decide

private theorem measured (j : ℕ) :
    (reroot FlagDiskDrawing.flower 12 1).distance j=level (before j) := by
  change (FlagDiskDrawing.dual B).dist (face B (before 0)) (face B (before j))=_
  rw [origin]
  exact distance check _

theorem upper_depth : (List.range 13).map (fun j=>((reroot FlagDiskDrawing.flower 12 1).distance j:ℤ))=Braden.highDepth := by
  simp_rw [measured]
  native_decide

private theorem pocket (j : ℕ) :
    (reroot (cups 6) 12 1).distance j=
      let v:=FlagMatchingTable.region 6 ((1+j)%12)
      if v=some (0:Fin 6) then 0 else if v=none then 1 else 2 := by
  exact fromPocket 0 _

theorem lower_depth : (List.range 13).map (fun j=>((reroot (cups 6) 12 1).distance j:ℤ))=Braden.lowDepth := by
  simp_rw [pocket]
  native_decide

theorem weights : smallLegWeights SmallWebs.flower 0 1 true=Braden.weights := by native_decide

theorem arrays :
    let lo:=(List.range 13).map (fun j=>((reroot (cups 6) 12 1).distance j:ℤ))
    let hi:=(List.range 13).map (fun j=>((reroot FlagDiskDrawing.flower 12 1).distance j:ℤ))
    let ν:=smallLegWeights SmallWebs.flower 0 1 true
    ∀side : Bool, standardized (rawRows side 6 (Braden.depthColumns ν lo))=Braden.lowTable ∧
      standardized (rawRows side 6 (Braden.depthColumns ν hi))=Braden.highTable := by
  dsimp only
  rw [lower_depth,upper_depth,weights]
  exact Braden.tableaux.1

end MuThree.Application.FlagBradenDrawing
