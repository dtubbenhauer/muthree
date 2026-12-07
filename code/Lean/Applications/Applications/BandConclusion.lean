import Applications.BandAsymptotic
import Applications.BandStirling
import Applications.BandPartitions

namespace MuThree.Application.BandRate
open Affine Affine.Band Affine.Windows Filter
open scoped Topology

/-- Even after the ordinary factorial loss, the normalized logarithmic
lower bound approaches the manuscript's exponent uniformly in the column. -/
theorem band_log_estimate (ε δ : ℝ) (hε : 0 < ε) (hsmall : ε < 1 / Real.exp 1)
    (hδ : 0 < δ) : LogEstimate ε δ := by
  have logtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have rate : binaryRate ε * Real.log 2 = ε*(Real.log (1/ε)-1) := by
    rw [binaryRate, div_mul_cancel₀ _ logtwo.ne', Real.log_div (by norm_num) (mul_ne_zero (Real.exp_pos _).ne' hε.ne'),
      Real.log_mul (Real.exp_pos _).ne' hε.ne', Real.log_exp, Real.log_div (by norm_num) hε.ne', Real.log_one]
    ring
  have loss : (binaryRate ε-δ)*Real.log 2 < ε*(Real.log (1/ε)-1) := by
    rw [← rate,sub_mul]
    linarith [mul_pos hδ logtwo]
  let factorialGain (m : ℕ) := 2*(⌊ε*(m:ℝ)⌋₊:ℝ)*Real.log (factorial m : ℝ) -
    Real.log (factorial (⌊ε*(m:ℝ)⌋₊*m) : ℝ)
  let columnLoss (m : ℕ) := Real.log (factorial (2*m+1) : ℝ)
  -- The partition bound costs at most 12m in the logarithm. The m² factor costs at most 2m more.
  have countLoss : Tendsto (fun m : ℕ => 14*(m:ℝ)/(m:ℝ)^2) atTop (𝓝 0) := by
    apply (tendsto_const_div_atTop_nhds_zero_nat (14:ℝ)).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    have pos : (0:ℝ) < m := by exact_mod_cast hm
    field_simp [pos.ne']
    ring
  have lim : Tendsto (fun m : ℕ => factorialGain m/(m:ℝ)^2 - 14*(m:ℝ)/(m:ℝ)^2 - columnLoss m/(m:ℝ)^2)
      atTop (𝓝 (ε*(Real.log (1/ε)-1))) := by
    simpa only [sub_zero] using ((factorial_ratio_limit ε hε).sub countLoss).sub column_factorial_limit
  have small_one : ε ≤ 1 := by
    have e : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    exact hsmall.le.trans ((div_le_one₀ (Real.exp_pos _)).mpr e)
  filter_upwards [lim.eventually_const_lt loss, eventually_ge_atTop 1] with m lower hm
  intro K R
  let h := ⌊ε * (m:ℝ)⌋₊
  have width : h*m ≤ m^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right m (Nat.floor_le_of_le (by nlinarith [mul_nonneg (sub_nonneg.mpr small_one) (Nat.cast_nonneg (α:=ℝ) m)]))
  have roster := BandPartitions.log_cumulative_le R hm width
  have width' : ((h*m:ℕ):ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast width
  have pos : 0 < (m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have logWidth := Real.log_le_log (by positivity : (0:ℝ)<(h*m:ℕ)+1)
    (show ((h*m:ℕ):ℝ)+1 ≤ ((m:ℝ)+1)^2 by nlinarith)
  rw [Real.log_pow] at logWidth
  have logRank := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<(m:ℝ)+1)
  have logm := Real.log_le_sub_one_of_pos pos
  change (binaryRate ε-δ) * (m:ℝ)^2 * Real.log 2 ≤ factorialGain m - 2*Real.log (m:ℝ) -
      Real.log (symSum (List.range (h*m+1)) (fun i => (R.parts i).length) : ℝ) - columnLoss m
  change (binaryRate ε-δ)*Real.log 2 < factorialGain m/(m:ℝ)^2-14*(m:ℝ)/(m:ℝ)^2-columnLoss m/(m:ℝ)^2 at lower
  rw [← sub_div, ← sub_div] at lower
  have main := (lt_div_iff₀ (sq_pos_of_pos pos)).mp lower
  norm_num only [Nat.cast_ofNat] at logWidth
  linarith

/-- For every positive loss in the binary exponent, all sufficiently large ranks
have a spherical coefficient in [k,k+εm²] and a coefficient in each ordinary
column in positive degree at most 2k+2εm²+a, with a common lower bound. -/
theorem narrow_asymptotic {ε : ℝ} (positive : 0 < ε) (small : ε < 1 / Real.exp 1)
    {δ : ℝ} (loss : 0 < δ) : NarrowRate ε δ :=
  narrow_of_logEstimate positive (band_log_estimate ε δ positive small loss)

/-- The explicit spherical rate already follows from the Schur identities. -/
theorem spherical_asymptotic {ε : ℝ} (positive : 0 < ε) (small : ε < 1 / Real.exp 1)
    {δ : ℝ} (loss : 0 < δ) : SphericalRate ε (binaryRate ε - δ) :=
  spherical_of_logEstimate positive (band_log_estimate ε δ positive small loss)

/-- Every positive window width admits a positive rate depending only on ε. -/
theorem positive_spherical_rate {ε : ℝ} (positive : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ SphericalRate ε c :=
  positive_spherical_of_estimates positive fun η pos small δ loss =>
    band_log_estimate η δ pos small loss

end MuThree.Application.BandRate
