import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GeomSum

open scoped BigOperators

namespace MuThree.Application.BandPartitions

/-- The sum of the weights exp(-i/m) is at most m+1, uniformly in the cutoff. -/
private theorem sum_weights (B m : ℕ) (hm : 1 ≤ m) :
    ∑ i ∈ Finset.range B, Real.exp (-((m:ℝ)⁻¹))^i ≤ m+1 := by
  let q := Real.exp (-((m:ℝ)⁻¹))
  have mp : 0 < (m:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hm
  have qp : 0 < q := Real.exp_pos _
  have q1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (inv_pos.mpr mp))
  have ratio : ((m:ℝ)+1)*q ≤ m := by
    dsimp [q]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have l := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (m:ℝ)⁻¹) mp.le
    rwa [mul_add, mul_inv_cancel₀ mp.ne', mul_one, add_comm 1] at l
  change ∑ i ∈ Finset.range B, q^i ≤ m+1
  apply le_of_mul_le_mul_right (a:=1-q) _ (sub_pos.mpr q1)
  rw [geom_sum_mul_neg]
  nlinarith [pow_nonneg qp.le B]

/-- Subsets of any finite initial interval whose entries sum to at most 3m².
The bound is uniform in the length of the interval. -/
theorem small_subsets (B m : ℕ) (hm : 1 ≤ m) :
    (((Finset.range B).powerset.filter (fun s => (∑ i ∈ s, i) ≤ 3*m^2)).card : ℝ)
      ≤ Real.exp (5*(m:ℝ)) := by
  classical
  let U := (Finset.range B).powerset
  let S := U.filter (fun s => (∑ i ∈ s, i) ≤ 3*m^2)
  let q := Real.exp (-((m:ℝ)⁻¹))
  have mp : (0:ℝ)<m := by exact_mod_cast Nat.zero_lt_of_lt hm
  have term (s : Finset ℕ) (hs : s ∈ S) :
      Real.exp (-3*(m:ℝ)) ≤ ∏ i ∈ s, q^i := by
    have h : (∑ i ∈ s, i) ≤ 3*m^2 := (Finset.mem_filter.mp hs).2
    have h' : (∑ i ∈ s, (i:ℝ)) ≤ 3*(m:ℝ)^2 := by
      simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using
        (show ((∑ i ∈ s, i : ℕ):ℝ) ≤ ((3*m^2:ℕ):ℝ) by exact_mod_cast h)
    dsimp [q]
    simp_rw [← Real.exp_nat_mul]
    rw [← Real.exp_sum, ← Finset.sum_mul, Real.exp_le_exp]
    rw [mul_neg, neg_mul, neg_le_neg_iff, ← div_eq_mul_inv, div_le_iff₀ mp]
    nlinarith
  have weighted : (S.card:ℝ)*Real.exp (-3*(m:ℝ)) ≤
      ∑ s ∈ U, ∏ i ∈ s, q^i := calc
    (S.card:ℝ)*Real.exp (-3*(m:ℝ)) = ∑ s ∈ S, Real.exp (-3*(m:ℝ)) := by simp
    _ ≤ ∑ s ∈ S, ∏ i ∈ s, q^i := Finset.sum_le_sum term
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by
      intro s hs _
      apply Finset.prod_nonneg
      intro i hi
      exact pow_nonneg (Real.exp_pos _).le _)
  have budget : ∑ s ∈ U, ∏ i ∈ s, q^i ≤ Real.exp ((m:ℝ)+1) := calc
    _ = ∏ i ∈ Finset.range B, (1+q^i) := (Finset.prod_one_add _).symm
    _ ≤ ∏ i ∈ Finset.range B, Real.exp (q^i) := by
      apply Finset.prod_le_prod
      · intro i hi
        have : 0 ≤ q^i := pow_nonneg (Real.exp_pos _).le _
        linarith
      · intro i hi
        simpa [add_comm] using Real.add_one_le_exp (q^i)
    _ = _ := (Real.exp_sum ..).symm
    _ ≤ _ := Real.exp_le_exp.mpr (sum_weights B m hm)
  change (S.card:ℝ) ≤ _
  apply le_of_mul_le_mul_right (a:=Real.exp (-3*(m:ℝ))) _ (Real.exp_pos _)
  rw [← Real.exp_add]
  exact (weighted.trans budget).trans (Real.exp_le_exp.mpr (by
    have : (1:ℝ) ≤ m := by exact_mod_cast hm
    linarith))

end MuThree.Application.BandPartitions
