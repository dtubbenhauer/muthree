import Applications.PermutationRank

/-! The maximal element in a two-flag double coset, Lemma 4B.1. Two full-flag
permutations project to the same relative position when their intersection
ranks agree at the partial-flag dimensions. Within each block the maximal
representative uses decreasing positions and decreasing values. -/
namespace MuThree.Application.FlagLongest
open PermutationRank

def Down {D : ℕ} (w : Perm D) (a b : ℕ) : Prop :=
  ∀i j : Fin D, a ≤ i.val → i < j → j.val < b → w j < w i

def Blocks {D : ℕ} (cut : ℕ → Prop) (w : Perm D) : Prop :=
  ∀i : ℕ, ∃a b, cut a ∧ cut b ∧ a ≤ i ∧ i ≤ b ∧ Down w a b

def SameFlags {D : ℕ} (right left : ℕ → Prop) (v w : Perm D) : Prop :=
  ∀r, right r → ∀s,left s → rank v r s=rank w r s

theorem rank_mono {D : ℕ} (w : Perm D) {a r : ℕ} (bound : a ≤ r) (s : ℕ) :
    rank w a s ≤ rank w r s := by
  apply Finset.sum_le_sum
  intro t _
  split_ifs  <;> omega

private def slots (D a b : ℕ) := ∑t : Fin D, if a ≤ t.val ∧ t.val < b then 1 else 0

private theorem gap {D : ℕ} (v : Perm D) {r b : ℕ} (s : ℕ) :
    rank v b s ≤ rank v r s+slots D r b := by
  unfold rank slots
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t _
  split_ifs  <;> omega

/-- Rank interpolation inside one reversed block holds without restrictions
on the other flag. If an earlier value is already below the cutoff, every
remaining value in the block is below it; otherwise the left endpoint gives
the middle rank. -/
theorem interpolate {D : ℕ} (w v : Perm D) {a r b s : ℕ} (ar : a ≤ r) (rb : r ≤ b)
    (down : Down w a b) (left : rank w a s ≤ rank v a s) (right : rank w b s ≤ rank v b s) :
    rank w r s ≤ rank v r s := by
  by_cases existsSmall : ∃i : Fin D, a ≤ i.val ∧ i.val < r ∧ (w i).val < s
  · obtain ⟨i,ai,ir,small⟩ := existsSmall
    have allSmall (j : Fin D) (lo : r ≤ j.val) (hi : j.val < b) : (w j).val < s := by
      have cmp : (w j).val < (w i).val := down i j ai
        (show i.val < j.val from lt_of_lt_of_le ir lo) hi
      omega
    have full : rank w b s=rank w r s+slots D r b := by
      unfold rank slots
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t _
      by_cases lo : r ≤ t.val  <;> by_cases hi : t.val < b
      · simp [lo,hi,allSmall t lo hi,show ¬t.val < r by omega]
      all_goals split_ifs  <;> omega
    have upper := gap (r:=r) (b:=b) v s
    omega
  · have flat : rank w r s=rank w a s := by
      apply Finset.sum_congr rfl
      intro t _
      have exclude : ¬ (a ≤ t.val ∧ t.val < r ∧ (w t).val < s) := fun h => existsSmall ⟨t,h⟩
      split_ifs  <;> omega
    exact flat ▸ left.trans (rank_mono v ar s)

/-- The Bruhat comparison is universal over *every* refinement with the
same partial rank matrix. Applying rank interpolation first to the inverse
and then to the permutation treats both flags. -/
theorem maximal {D : ℕ} {right left : ℕ → Prop} (w v : Perm D)
    (position : Blocks right w) (value : Blocks left w.symm) (same : SameFlags right left v w) :
    Bruhat v w := by
  intro r s
  have first (i : ℕ) (cut : right i) : rank w i s ≤ rank v i s := by
    obtain ⟨a,b,ha,hb,aa,bb,down⟩ := value s
    have atCut (j : ℕ) (hc : left j) : rank w.symm j i ≤ rank v.symm j i := by
      rw [inverse_rank,inverse_rank,same i cut j hc]
    have hh := interpolate w.symm v.symm aa bb down (atCut a ha) (atCut b hb)
    simpa [inverse_rank] using hh
  obtain ⟨a,b,ha,hb,aa,bb,down⟩ := position r
  exact interpolate w v aa bb down (first a ha) (first b hb)

end MuThree.Application.FlagLongest
