import MuThree.StripVariationKL
import MuThree.StripMass
import MuThree.StripAllTopData

/-! Exact finite rank witnesses in §6C and the individual local
colorings and vectors in Appendix CC. -/
namespace MuThree.Strip.Examples
open WebMu.Revised WebMu.Revised.Family Variation
open MuThree.StripMass

def a := permutation (lowerWord [[0,0,0,1,1,1,2,2,2]] [0,0,1,1,2,2])
def y := permutation (Words.upper 1)

theorem incomparable_counts :
    coxeterLength y=coxeterLength a+29 ∧ rankCount a 18 15=8 ∧ rankCount y 18 15=9 := by decide

theorem incomparable : ¬ RankLe a y ∧ ¬ RankLe y a := by
  refine ⟨fun h=>?_,fun h=>?_⟩
  · have bad:=h.2 18 15
    rw [incomparable_counts.2.1,incomparable_counts.2.2] at bad
    omega
  · exact (by decide : ¬rankCount a 1 3 ≤ rankCount y 1 3) (h.2 1 3)

theorem admissible : [0,0,0,1,1,1,2,2,2] ∈ decorations 9 ∧ [0,0,1,1,2,2] ∈ decorations 6 := by native_decide

theorem cubic (t : Int) : polynomialValue true 3 t=28+16*t+t^2 := by
  rw [phi_recurrence 1 t,phi_recurrence 0 t,phi_one,initial_value]
  simp only [Int.pow_succ,Int.pow_zero,Int.one_mul,Int.mul_add,Int.add_mul]
  omega

def colorRows : List (List Nat × Nat × Nat × Int × Int) :=
  enumerate middleCell (fun w d acc=>
    if indexCut w middleCell.west=13 && indexCut w middleCell.east=17 then
      let splits:=middleCell.vertices.countP (fun v=>v.split && label v.negative w[v.left]! > label v.negative w[v.right]!)
      let merges:=middleCell.vertices.countP (fun v=>!v.split && label v.negative w[v.left]! < label v.negative w[v.right]!)
      let free:=(StripMass.Circuits.cellData.outputWires.filter (· ∈ StripMass.Circuits.cellData.free)).map (fun i=>w[i]!)
      (free,splits,merges,finishedDegree middleCell w 0,d)::acc
    else acc) middleCell.vertices (Array.replicate middleCell.wires 3) 0 []

theorem pigments :
    colorRows=[([2,1,1,0,2,0],8,7,2,3),([0,1,1,2,2,0],6,6,2,2)] := by native_decide

theorem local_transfer :
    (midHistogram.toList.filterMap (fun ((i,j,d),c)=>if i=13 && j=17 then some (d,c) else none)).mergeSort
      (fun a b=>decide (a.1≤b.1))=[(2,1),(3,1)] ∧
    potential 13-potential 17= -2 ∧ middle 0 13 17=1 ∧ middle 1 13 17=1 := by native_decide

theorem vectors :
    ((List.finRange 27).map (fun i=>(StripMass.g i,StripMass.h i)))=
      [(0,0),(0,0),(0,0),(26,52),(26,52),(52,104),(0,0),(0,0),(0,0),
       (0,0),(0,0),(0,0),(35,52),(35,52),(0,0),(26,52),(26,52),(0,0),
       (0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)] := by native_decide

end MuThree.Strip.Examples
