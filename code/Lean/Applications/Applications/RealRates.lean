import Applications.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
namespace MuThree.Application
open Affine Affine.Windows

theorem reciprocal_tolerance (δ : ℝ) (positive : 0<δ) :
    ∃ r : ℕ, 1≤r ∧ 1≤(r:ℝ)*δ := by
  obtain ⟨r,hr⟩ := exists_nat_gt (1/δ)
  have h := (div_lt_iff₀ positive).mp hr
  refine ⟨r,?_,le_of_lt h⟩
  by_contra zero
  have : r=0 := by omega
  norm_num [this] at h

theorem real_growth (m r x : ℕ) (δ : ℝ) (hr : 1≤r) (δr : 1≤(r:ℝ)*δ)
    (lower : 2^(m*m-m*m/r) ≤ x) :
    (2:ℝ)^((1-δ)*(m:ℝ)^2) ≤ x := by
  have pos : 0<(r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have div : ((m*m/r:ℕ):ℝ)*r ≤ (m:ℝ)*m := by
    exact_mod_cast Nat.div_mul_le_self (m*m) r
  have le : ((m*m/r:ℕ):ℝ) ≤ (m:ℝ)^2*δ := by
    apply le_of_mul_le_mul_right (a:= (r:ℝ)) _ pos
    linarith [mul_le_mul_of_nonneg_left δr (sq_nonneg (m:ℝ))]
  have le' : (1-δ)*(m:ℝ)^2 ≤ ((m*m-m*m/r:ℕ):ℝ) := by
    rw [Nat.cast_sub (Nat.div_le_self _ _),Nat.cast_mul]
    linarith [sq (m:ℝ)]
  calc (2:ℝ)^((1-δ)*(m:ℝ)^2) ≤ (2:ℝ)^((m*m-m*m/r:ℕ):ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) le'
       _ = ((2^(m*m-m*m/r):ℕ):ℝ) := by simp
       _ ≤ _ := by exact_mod_cast lower

/-- The middle row of Theorem 1E.3 with its literal real tolerance.
The cutoff C and minimum rank M are uniform over all the windows. -/
theorem real_second_bound (δ : ℝ) (positive : 0<δ) :
    ∃ C M : ℕ, ∀ m ≥ M, ∀ (D : KLWindows m) (K : ℕ→ℕ),
      NR_charge_formula m K → NR_spherical D K →
      ∀ c : Window (2*m+1), inCoset m c → (∀ g, Bruhat (right c g) c) →
      ∃ d : ℤ, 1≤d ∧ d≤(C*(m*m):ℕ) ∧ (2:ℝ)^((1-δ)*(m:ℝ)^2) ≤
        (normalizeCoeff (D.polynomial D.longest c) ((D.coxLength c:ℤ)-D.coxLength D.longest) d:ℝ) := by
  obtain ⟨r,hr,δr⟩ := reciprocal_tolerance δ positive
  obtain ⟨C,M,estimate⟩ := Walks.second_exponential_bound r hr
  refine ⟨C,M,?_⟩
  intro m hm D K q sph c hc hmax
  obtain ⟨d,lo,hi,lower⟩ := estimate m hm D K q sph c hc hmax
  exact ⟨d,lo,hi,real_growth m r _ δ hr δr lower⟩

open Guralnick Cohomology

/-- Lemma 7A.1 with an arbitrary real tolerance. All three witnessing
degrees and the prime threshold are fixed before the prime is chosen. -/
theorem real_cohomology_bounds (δ : ℝ) (positive : 0<δ) :
    ∃ C M : ℕ, ∀ m, ∀ _ : 2≤m, ∀ (D : KLWindows m)
      (K : ℕ→ℕ) (_ : NR_charge_formula m K) (_ : NR_spherical D K)
      (W : Mean.CharacterData m) (_ : Mean.RootStrings m W) (_ : Kostant.Formulas m W K)
      (L : ParabolicLaws m D) (_ : AlgebraicLaws m D L),
    ∃ d₁ d₂ d₃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀<p →
      ∃ V : Rep (ZMod p) (PSL m p), AbsolutelyAdmissible V ∧
        FirstRow m d₁ (finiteDimension V d₁) ∧
        (M≤m → 1≤d₂ ∧ d₂≤C*m^2 ∧ (2:ℝ)^((1-δ)*(m:ℝ)^2) ≤ finiteDimension V d₂) ∧
        ThirdRow m d₃ (finiteDimension V d₃) := by
  obtain ⟨r,hr,δr⟩ := reciprocal_tolerance δ positive
  obtain ⟨C,M,est⟩ := cohomology_bounds r hr
  refine ⟨C,M,?_⟩
  intro m hm D K charge sphere W roots weights L alg
  obtain ⟨d₁,d₂,d₃,p₀,claim⟩ := est m hm D K charge sphere W roots weights L alg
  refine ⟨d₁,d₂,d₃,p₀,?_⟩
  intro p inst hp
  obtain ⟨V,ok,first,second,third⟩ := claim p hp
  refine ⟨V,ok,first,?_,third⟩
  intro hm
  obtain ⟨pos,cut,low⟩ := second hm
  exact ⟨pos,by simpa [pow_two] using cut,real_growth m r _ δ hr δr low⟩

end MuThree.Application
