import Mathlib.Analysis.SpecialFunctions.Stirling
import MuThree.AffineWindows

open Filter
open scoped Topology

namespace MuThree.Application.BandRate
open Affine.Windows

private theorem factorial_eq_nat (n : ℕ) : factorial n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [factorial, Nat.factorial_succ, ih]

private theorem log_div_nat : Tendsto (fun n : ℕ => Real.log (n : ℝ) / n) atTop (𝓝 0) := by
  have bound := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa using bound

/-- Relative to n, the error in the two leading terms of log(n!) tends to zero. -/
private noncomputable def remainder (n : ℕ) : ℝ :=
  Real.log (factorial n : ℝ) / n - Real.log n + 1

private theorem remainder_limit : Tendsto remainder atTop (𝓝 0) := by
  have stirling := (Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have logTwo := (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).add log_div_nat
  have limit := stirling.add (logTwo.const_mul (1 / 2 : ℝ))
  simp only [add_zero, mul_zero] at limit
  apply limit.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have pos : (0 : ℝ) < n := by exact_mod_cast hn
  dsimp [remainder, Function.comp_def]
  rw [factorial_eq_nat, Stirling.log_stirlingSeq_formula, Real.log_div pos.ne' (Real.exp_pos 1).ne',
    Real.log_exp, Real.log_mul (by norm_num : (2:ℝ) ≠ 0) pos.ne']
  field_simp [pos.ne']
  ring

private theorem log_factorial_formula (n : ℕ) (hn : 0 < n) :
    Real.log (factorial n : ℝ) = n * (Real.log n - 1 + remainder n) := by
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  dsimp [remainder]
  field_simp [pos.ne']
  ring

/-- Putting h = ⌊εm⌋ into the factorial ratio of the finite band bound.
The ordinary natural logarithm is used on both sides. -/
theorem factorial_ratio_limit (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m : ℕ =>
      (2*(⌊ε*(m:ℝ)⌋₊:ℝ)*Real.log (factorial m : ℝ) -
        Real.log (factorial (⌊ε*(m:ℝ)⌋₊*m) : ℝ)) / (m:ℝ)^2)
      atTop (𝓝 (ε*(Real.log (1/ε)-1))) := by
  let h (m : ℕ) := ⌊ε*(m:ℝ)⌋₊
  have hh : Tendsto h atTop atTop := tendsto_nat_floor_mul_atTop ε hε
  have hhm : Tendsto (fun m => h m * m) atTop atTop := by
    apply tendsto_atTop_mono' _ _ tendsto_id
    filter_upwards [hh.eventually_ge_atTop 1] with m hm
    simpa using Nat.mul_le_mul_right m hm
  have proportion : Tendsto (fun m => (h m : ℝ)/(m:ℝ)) atTop (𝓝 ε) :=
    (tendsto_nat_floor_mul_div_atTop hε.le).comp tendsto_natCast_atTop_atTop
  have limit := proportion.mul (((proportion.inv₀ hε.ne').log (inv_ne_zero hε.ne')).sub
    (tendsto_const_nhds (x:= (1:ℝ))) |>.add (remainder_limit.const_mul 2) |>.sub
    (remainder_limit.comp hhm))
  simp only [mul_zero,add_zero,sub_zero] at limit
  rw [one_div]
  apply limit.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ), hh.eventually_gt_atTop 0] with m hm hp
  have mp : (0:ℝ)<m := by exact_mod_cast hm
  have rp : (0:ℝ)<h m := by exact_mod_cast hp
  change _ = (2 * (h m : ℝ) * Real.log (factorial m : ℝ) -
    Real.log (factorial (h m*m) : ℝ)) / (m:ℝ)^2
  dsimp only [Function.comp_apply]
  rw [log_factorial_formula m hm, log_factorial_formula (h m*m) (Nat.mul_pos hp hm),
    Nat.cast_mul, Real.log_inv, Real.log_div rp.ne' mp.ne', Real.log_mul rp.ne' mp.ne']
  field_simp [mp.ne']
  ring

private theorem log_factorial_div_square :
    Tendsto (fun n : ℕ => Real.log (factorial n : ℝ)/(n:ℝ)^2) atTop (𝓝 0) := by
  have limit := log_div_nat.add ((remainder_limit.sub (tendsto_const_nhds (x:=(1:ℝ)))).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ)))
  simp only [add_zero] at limit
  apply limit.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have pos : (0:ℝ)<n := by exact_mod_cast hn
  rw [log_factorial_formula n hn]
  field_simp [pos.ne']
  ring

/-- The ordinary-column averaging loss (2m+1)! is subexponential on the m² scale. -/
theorem column_factorial_limit :
    Tendsto (fun m : ℕ => Real.log (factorial (2*m+1) : ℝ)/(m:ℝ)^2) atTop (𝓝 0) := by
  have grow : Tendsto (fun m : ℕ => 2*m+1) atTop atTop :=
    tendsto_atTop_mono (fun m => show m ≤ 2*m+1 by omega) tendsto_id
  have lim := (log_factorial_div_square.comp grow).mul
    (((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).const_add 2).pow 2)
  simp only [zero_mul] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  have pos : (0:ℝ) < m := by exact_mod_cast hm
  dsimp only [Function.comp_apply]
  push_cast
  have hp : (2*(m:ℝ)+1) ≠ 0 := by positivity
  field_simp [pos.ne',hp]

end MuThree.Application.BandRate
