import MuThree.AnnularSweeps

namespace MuThree.Annular

def tally : List Int → Row
  | [] => vacant
  | x::xs => plus (block x 1) (tally xs)

def finalRow (m i : Nat) : List Int :=
  if i=0 then [(m:Int)-1,1-m]
  else if i≤lastPos m then
    if i=pause m then [(i:Int)+1-m,1-m] else [(i:Int)+1-m]
  else []

theorem swept_row (m : Nat) (hm : 2≤m) (i : Nat) :
    backwardSweeps m (m-1) i=tally (finalRow m i) := by
  rw [after_backward m (m-1) hm (by omega)]
  have pos : m≤pause m ∧ pause m≤lastPos m := by unfold pause lastPos; omega
  have same : (1≤i ∧ i<m+(m-1)) ↔ (0<i ∧ i≤lastPos m) := by unfold lastPos; omega
  have h1 : m-(m-1)=1 := by omega
  have ht : ((m-1:Nat):Int)=(m:Int)-1 := by omega
  by_cases zero : i=0
  · subst i
    simp [backState,backFrame,deposit,finalRow,tally,show 0≠pause m by omega,h1,ht,plus_comm]
  · by_cases q : i=pause m
    · have hi : i≤lastPos m := by omega
      have yes : 1≤i ∧ i<m+(m-1) := same.mpr ⟨by omega,hi⟩
      simp only [backState,deposit,if_neg zero,backFrame,if_pos yes,if_pos q,finalRow,if_pos hi,tally,plus_vacant]
    · by_cases hi : i≤lastPos m
      · have yes := same.mpr (show 0<i ∧ i≤lastPos m by omega)
        simp [backState,backFrame,deposit,finalRow,tally,zero,q,hi,yes]
      · have no := fun (h : 1≤i ∧ i<m+(m-1)) => hi (same.mp h).2
        simp only [backState,backFrame,deposit,if_neg zero,if_neg no,if_neg q,finalRow,if_neg hi,tally]

theorem sorted_row (m i : Nat) (hm : 2≤m) : (finalRow m i).Pairwise (·≥·) := by
  unfold finalRow
  repeat' split
  all_goals simp <;> omega

/-- In the longest representative periods are read in descending order at
each output row. Rows 0 and pause m each contribute two residues. -/
def rowOf (m k : Nat) : Nat :=
  if k<2 then 0 else if k≤pause m+1 then k-1 else if k=pause m+2 then pause m else k-2

def slotOf (m k : Nat) : Nat := if k=1 ∨ k=pause m+2 then 1 else 0

private theorem primary (m i : Nat) (lo : 0<i) (hi : i≤lastPos m) :
    (finalRow m i)[0]?=some ((i:Int)+1-m) := by
  simp only [finalRow,if_neg (by omega : i≠0),if_pos hi]
  split <;> rfl

private theorem pause_limits (m : Nat) (hm : 2≤m) :
    m≤pause m ∧ pause m≤lastPos m ∧ lastPos m=2*m-2 ∧ pause m=2*m-2-m%2 := by
  unfold pause lastPos; omega

theorem literal_winding (m k : Nat) (hm : 2≤m) (bound : k≤2*m) :
    (finalRow m (rowOf m k))[slotOf m k]? = some (Affine.Weight.z m k) := by
  obtain ⟨lo,hi,top,q⟩ := pause_limits m hm
  by_cases z : k=0
  · subst k; simp [rowOf,slotOf,finalRow,Affine.Weight.z]
  by_cases u : k=1
  · subst k; simp [rowOf,slotOf,finalRow,Affine.Weight.z,show 1≠2*m by omega,show 1+1≠2*m by omega]
  by_cases early : k≤pause m+1
  · have r : rowOf m k=k-1 := by simp [rowOf,show ¬k<2 by omega,early]
    have j : slotOf m k=0 := by simp [slotOf,u,show k≠pause m+2 by omega]
    rw [r,j,primary _ _ (by omega) (by omega)]
    simp only [Affine.Weight.z,if_neg z,if_neg (by omega : k≠2*m),
      if_neg (by omega : ¬(m%2=1 ∧ k+1=2*m)),Option.some.injEq]
    omega
  by_cases extra : k=pause m+2
  · have r : rowOf m k=pause m := by simp only [rowOf,if_neg (by omega : ¬k<2),if_neg early,if_pos extra]
    have j : slotOf m k=1 := by simp [slotOf,extra]
    rw [r,j]
    simp only [finalRow,if_neg (by omega : pause m≠0),if_pos hi,ite_true]
    change some (1-(m:Int))=some (Affine.Weight.z m k)
    unfold Affine.Weight.z; split <;> (try split) <;> (try split) <;> congr 1 <;> omega
  · have r : rowOf m k=k-2 := by simp only [rowOf,if_neg (by omega : ¬k<2),if_neg early,if_neg extra]
    have j : slotOf m k=0 := by simp [slotOf,u,extra]
    rw [r,j,primary _ _ (by omega) (by omega)]
    have odd : m%2≠0 := by omega
    simp only [Affine.Weight.z,if_neg z,if_pos (by omega : k=2*m),if_neg odd,Option.some.injEq]
    omega

private theorem inverse_decode (m k : Nat) (hm : 2≤m) (hk : k≤2*m) :
    (if rowOf m k=0 then slotOf m k else if rowOf m k≤pause m
      then rowOf m k+1+slotOf m k else rowOf m k+2)=k := by
  obtain ⟨lo,hi,top,q⟩ := pause_limits m hm
  unfold rowOf slotOf
  repeat' first | split | omega

/-- Every slot occurs exactly once in this ordering of the entire column. -/
theorem every_slot (m i j : Nat) (hm : 2≤m) (valid : j<(finalRow m i).length) :
    ∃ k : Nat, k≤2*m ∧ rowOf m k=i ∧ slotOf m k=j ∧
      ∀ q, q≤2*m → rowOf m q=i → slotOf m q=j → q=k := by
  let k := if i=0 then j else if i≤pause m then i+1+j else i+2
  obtain ⟨lo,hi,top,q⟩ := pause_limits m hm
  have facts : k≤2*m ∧ rowOf m k=i ∧ slotOf m k=j := by
    unfold finalRow at valid
    dsimp [k]
    unfold rowOf slotOf
    repeat' first | split at valid | split | (simp only [List.length_cons,List.length_nil] at valid; omega)
  refine ⟨k,facts.1,facts.2.1,facts.2.2,?_⟩
  intro r hr a b
  have inv := inverse_decode m r hm hr
  rw [a,b] at inv
  exact inv.symm

end MuThree.Annular
