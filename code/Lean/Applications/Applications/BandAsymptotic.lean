import Applications.BandRate

noncomputable section
namespace MuThree.Application.BandRate
open Affine Affine.Band Affine.Windows Filter

/-- The base-two rate obtained by taking the band height to be ⌊εm⌋. -/
def binaryRate (ε : ℝ) : ℝ := ε * Real.log (1 / (Real.exp 1 * ε)) / Real.log 2

/-- A lower bound in natural logarithms, including the finite Weyl-group
order lost in transferring a spherical coefficient to an ordinary column. -/
def LogEstimate (ε δ : ℝ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ (K : ℕ → ℕ) (R : SchurData m K),
    let h := ⌊ε * (m : ℝ)⌋₊
    (binaryRate ε - δ) * (m : ℝ)^2 * Real.log 2 ≤
      (2 * (h : ℝ)) * Real.log (factorial m : ℝ)
      - Real.log (factorial (h*m) : ℝ) - 2 * Real.log (m : ℝ)
      - Real.log (symSum (List.range (h*m+1)) (fun i => (R.parts i).length) : ℝ)
      - Real.log (factorial (2*m+1) : ℝ)

/-- The degree, coefficient and quantifier conventions of the unnumbered
ordinary and spherical estimates following Lemma 7D.1. -/
def NarrowRate (ε δ : ℝ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ (K : ℕ → ℕ) (R : SchurData m K) (_ : LowDegreeLaws R)
      (D : KLWindows m) (_ : NR_spherical D K),
    let k := triangular m - 1
    ∃ j : ℕ, k ≤ j ∧ (j : ℝ) ≤ k + ε*(m : ℝ)^2 ∧
      (2 : ℝ)^((binaryRate ε - δ)*(m : ℝ)^2) ≤ K j ∧
      ∀ c, inCoset m c → (∀ g, Bruhat (right c g) c) →
        ∃ d : ℤ, 1 ≤ d ∧ (d : ℝ) ≤ 2*k+2*ε*(m : ℝ)^2+(m*(2*m+1) : ℕ) ∧
          (2 : ℝ)^((binaryRate ε - δ)*(m : ℝ)^2) ≤
            (normalizeCoeff (D.polynomial D.longest c) ((D.coxLength c : ℤ)-D.coxLength D.longest) d : ℝ)

/-- The purely spherical assertion requires only the Schur data. -/
def SphericalRate (ε c : ℝ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ (K : ℕ → ℕ) (R : SchurData m K) (_ : LowDegreeLaws R),
    let k := triangular m - 1
    ∃ j : ℕ, k ≤ j ∧ (j : ℝ) ≤ k+ε*(m : ℝ)^2 ∧ (2 : ℝ)^(c*(m : ℝ)^2) ≤ K j

private theorem fac_pos (n : ℕ) : 0 < factorial n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih

private theorem exp_bound (m h S x : ℕ) {t : ℝ} (rank : 0 < m)
    (finiteBound : factorial m ^ (2*h) ≤
      m^2 * factorial (h*m) * S * factorial (2*m+1) * x)
    (logs : t * Real.log 2 ≤
      2*(h : ℝ)*Real.log (factorial m : ℝ) - Real.log (factorial (h*m) : ℝ)
      - 2*Real.log (m : ℝ) - Real.log (S : ℝ) - Real.log (factorial (2*m+1) : ℝ)) :
    (2 : ℝ)^t ≤ x := by
  have num := Nat.pow_pos (fac_pos m) (n:=2*h)
  have entire := lt_of_lt_of_le num finiteBound
  have hx : x ≠ 0 := by rintro rfl; simp at entire
  have hS : S ≠ 0 := by rintro rfl; simp at entire
  have hx' : (0 : ℝ) < x := by exact_mod_cast Nat.pos_of_ne_zero hx
  have hS' : (0 : ℝ) < S := by exact_mod_cast Nat.pos_of_ne_zero hS
  have hm' : (0 : ℝ) < m := by exact_mod_cast rank
  have hfac (n : ℕ) : 0 < (factorial n : ℝ) := by exact_mod_cast fac_pos n
  have prod : (factorial m : ℝ)^(2*h) ≤ (m : ℝ)^2 * (factorial (h*m) : ℝ) *
      (S : ℝ) * (factorial (2*m+1) : ℝ) * (x : ℝ) := by exact_mod_cast finiteBound
  have logProd := Real.log_le_log (pow_pos (hfac m) (2*h)) prod
  have hF := hfac (h*m)
  have hG := hfac (2*m+1)
  simp (disch := positivity) only [Real.log_mul, Real.log_pow,
    Nat.cast_mul, Nat.cast_ofNat] at logProd
  rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_log hx']
  apply Real.exp_le_exp.mpr
  rw [mul_comm (Real.log 2)]
  linarith

private theorem band_ranks {ε : ℝ} (positive : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, 2 ≤ m ∧ 1 ≤ ⌊ε * (m : ℝ)⌋₊ := by
  obtain ⟨B, big⟩ := exists_nat_gt (1/ε)
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop B] with m hm hm'
  refine ⟨hm, (Nat.one_le_floor_iff _).mpr ?_⟩
  obtain bound := (div_lt_iff₀ positive).mp big
  have le : (B : ℝ) ≤ m := by exact_mod_cast hm'
  nlinarith [mul_le_mul_of_nonneg_left le positive.le]

private theorem floor_window (ε : ℝ) (m : ℕ) (positive : 0 ≤ ε) :
    ((⌊ε * (m : ℝ)⌋₊ * m : ℕ) : ℝ) ≤ ε*(m : ℝ)^2 := by
  rw [Nat.cast_mul, pow_two, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg positive (Nat.cast_nonneg _))) (Nat.cast_nonneg _)

private theorem insert_factorial (m h S x : ℕ)
    (bound : factorial m^(2*h) ≤ m^2 * factorial (h*m) * S * x) :
    factorial m^(2*h) ≤ m^2 * factorial (h*m) * S * factorial (2*m+1) * x := by
  apply bound.trans
  apply Nat.mul_le_mul_right
  exact Nat.le_mul_of_pos_right _ (fac_pos _)

theorem spherical_of_logEstimate {ε δ : ℝ} (positive : 0 < ε) (estimate : LogEstimate ε δ) :
    SphericalRate ε (binaryRate ε - δ) := by
  filter_upwards [band_ranks positive, estimate] with m hm hlog
  intro K R L
  let h := ⌊ε * (m : ℝ)⌋₊
  obtain ⟨j, lo, hi, bound⟩ := (first_spherical_charges m hm.1 K R L).2.2.2.2 h hm.2
  refine ⟨j, lo, ?_, exp_bound _ _ _ _ (by omega) (insert_factorial _ _ _ _ bound) (hlog K R)⟩
  have u : (j : ℝ) ≤ ((triangular m - 1 : ℕ) : ℝ) + ((h*m : ℕ) : ℝ) := by exact_mod_cast hi
  exact u.trans (add_le_add_left (floor_window ε m positive.le) _)

theorem narrow_of_logEstimate {ε δ : ℝ} (positive : 0 < ε) (estimate : LogEstimate ε δ) :
    NarrowRate ε δ := by
  filter_upwards [band_ranks positive, estimate] with m hm hlog
  intro K R L D spherical
  let h := ⌊ε * (m : ℝ)⌋₊
  obtain ⟨j, lo, hi, bound, ordinary⟩ := narrow_windows m h hm.1 hm.2 K R L D spherical
  have window := floor_window ε m positive.le
  have uj : (j : ℝ) ≤ ((triangular m - 1 : ℕ) : ℝ) + ((h*m : ℕ) : ℝ) := by exact_mod_cast hi
  refine ⟨j, lo, uj.trans (add_le_add_left window _),
    exp_bound _ _ _ _ (by omega) (insert_factorial _ _ _ _ bound) (hlog K R), ?_⟩
  intro c hc hmax
  obtain ⟨d, loD, hiD, finiteBound⟩ := ordinary c hc hmax
  refine ⟨d, loD, ?_, exp_bound _ _ _ _ (by omega) finiteBound (hlog K R)⟩
  have ud : (d : ℝ) ≤ 2*(((triangular m - 1 : ℕ) : ℝ)+((h*m : ℕ) : ℝ))+
      ((m*(2*m+1) : ℕ) : ℝ) := by exact_mod_cast hiD
  change ((h*m : ℕ) : ℝ) ≤ ε*(m : ℝ)^2 at window
  linarith

/-- Shrinking any positive window to a width below 1/e gives a
strictly positive exponential rate using only spherical data. -/
theorem positive_spherical_of_estimates {ε : ℝ} (positive : 0 < ε)
    (estimates : ∀ η : ℝ, 0 < η → η < 1 / Real.exp 1 →
      ∀ δ : ℝ, 0 < δ → LogEstimate η δ) : ∃ c : ℝ, 0 < c ∧ SphericalRate ε c := by
  let η := min ε (1 / Real.exp 1) / 2
  have posE := Real.exp_pos 1
  have minpos : 0 < min ε (1 / Real.exp 1) := lt_min positive (by positivity)
  have posη : 0 < η := by dsimp [η]; linarith
  have small : η < 1 / Real.exp 1 := by
    dsimp [η]; linarith [min_le_right ε (1 / Real.exp 1)]
  have sub : η ≤ ε := by dsimp [η]; linarith [min_le_left ε (1 / Real.exp 1)]
  have eη : 0 < Real.exp 1 * η := mul_pos posE posη
  have logpos : 0 < Real.log (1 / (Real.exp 1 * η)) := by
    apply Real.log_pos
    apply (lt_div_iff₀ eη).mpr
    linarith [(lt_div_iff₀ posE).mp small]
  have ratepos : 0 < binaryRate η := div_pos (mul_pos posη logpos) (Real.log_pos (by norm_num))
  let δ := binaryRate η / 2
  have posδ : 0 < δ := by dsimp [δ]; positivity
  obtain rate := spherical_of_logEstimate posη (estimates η posη small δ posδ)
  refine ⟨binaryRate η - δ, by dsimp [δ]; linarith, ?_⟩
  filter_upwards [rate] with m claim
  intro K R L
  obtain ⟨j, lo, hi, bound⟩ := claim K R L
  exact ⟨j, lo, hi.trans (add_le_add_left (mul_le_mul_of_nonneg_right sub (sq_nonneg _)) _), bound⟩

end MuThree.Application.BandRate
