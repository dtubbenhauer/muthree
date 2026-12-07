import MuThree.FlagLabelsAligned
import WebMu.Revised.Family

/-! The unaligned Braden example in §4A, from the *published boundary weights
and sector depths* through both signed tableaux, both standardized arrays,
forward RSK and the rank and length comparisons. -/
namespace MuThree.FlagLabels.Braden
open WebMu.Revised.RSKBumping
open WebMu.Revised.Family (coxeterLength rankCount)

def weights : List Nat := [2,2,1,1,2,2,1,1,2,2,1,1]
def lowDepth : List Int := [0,1,2,1,2,1,2,1,2,1,2,1,0]
def highDepth : List Int := [0,1,2,3,4,4,4,4,4,3,2,1,0]

/-- Each leg i contributes to column 2-δ when positive and to the two
columns other than 2+δ when negative (δ is the change in sector depth). -/
def depthColumns (ws : List Nat) (depths : List Int) : List (List Nat) :=
  ([1,2,3] : List Int).map fun col =>
    (((ws.zip (depths.zip depths.tail)).zipIdx 1).filter (fun ((w,a,b),_) =>
      if w=1 then col=2-(b-a) else col≠2+(b-a))).map Prod.snd

def lower : List Nat := [1,4,3,2,7,6,5,8]
def upper : List Nat := [4,6,7,1,8,2,3,5]
def lowTable : List (List Nat) := [[1,2,5,8],[3,6],[4,7]]
def highTable : List (List Nat) := [[1,2,3,5],[4,6,7,8]]

theorem signed_columns :
    depthColumns weights lowDepth =
      [[1,2,4,6,8,10],[1,2,5,6,9,10],[3,5,7,9,11,12]] ∧
    depthColumns weights highDepth =
      [[1,2,3,4,5,6],[1,2,7,8,9,10],[5,6,9,10,11,12]] := by decide

theorem tableaux :
    (∀ side : Bool, standardized (rawRows side 6 (depthColumns weights lowDepth)) = lowTable ∧
      standardized (rawRows side 6 (depthColumns weights highDepth)) = highTable) ∧
    computation lower = ⟨lowTable,lowTable⟩ ∧ computation upper = ⟨highTable,highTable⟩ := by decide

theorem lengths : coxeterLength lower = 6 ∧ coxeterLength upper = 14 := by decide

theorem rank_inequalities : ∀ j k : Fin 9, rankCount upper j k ≤ rankCount lower j k := by decide

private theorem cap_threshold (w : List Nat) (k : Nat) (h : ∀ x∈w,x≤8) :
    WebMu.Revised.Family.natSmaller (min k 8+1) w = WebMu.Revised.Family.natSmaller (k+1) w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have q : x<min k 8+1 ↔ x<k+1 := by omega
    simp only [WebMu.Revised.Family.natSmaller,q,ih (fun y hy => h y (by simp [hy]))]

private theorem cap_rank (w : List Nat) (size : w.length=8) (h : ∀ x∈w,x≤8) (j k : Nat) :
    rankCount w (min j 8) (min k 8)=rankCount w j k := by
  unfold rankCount
  have eq : w.take (min j 8)=w.take j := by
    by_cases hj : j≤8
    · rw [Nat.min_eq_left hj]
    · rw [Nat.min_eq_right (by omega),List.take_of_length_le (by omega),List.take_of_length_le (by omega)]
  rw [eq,cap_threshold _ _ (fun x hx => h x (List.mem_of_mem_take hx))]

theorem strict_bruhat : WebMu.Revised.Family.RankLe lower upper ∧ lower≠upper := by
  have low : ∀ x∈lower,x≤8 := by simp [lower]
  have high : ∀ x∈upper,x≤8 := by simp [upper]
  refine ⟨⟨by decide,?_⟩,by decide⟩
  intro j k
  rw [←cap_rank upper (by decide) high j k,←cap_rank lower (by decide) low j k]
  exact rank_inequalities ⟨min j 8,by omega⟩ ⟨min k 8,by omega⟩

end MuThree.FlagLabels.Braden
