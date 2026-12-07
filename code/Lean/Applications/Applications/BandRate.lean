import Applications.RealRates
import MuThree.AffineFirstCharges

namespace MuThree.Application.BandRate
open Affine Affine.Band Affine.Windows

private theorem factorial_positive (n : ℕ) : 0 < factorial n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih

/-- The two narrow windows in §7D (lines 2802–2808), with the exact finite
factorial estimate before applying Stirling and partition growth. The same
spherical coefficient supplies the lower bound in every right-maximal column. -/
theorem narrow_windows (m h : ℕ) (hm : 2 ≤ m) (hh : 1 ≤ h)
    (K : ℕ → ℕ) (R : SchurData m K) (L : LowDegreeLaws R)
    (D : KLWindows m) (spherical : NR_spherical D K) :
    let k := triangular m - 1
    let denominator := m^2 * factorial (h*m) *
      symSum (List.range (h*m+1)) (fun i => (R.parts i).length)
    ∃ j, k ≤ j ∧ j ≤ k+h*m ∧ factorial m^(2*h) ≤ denominator*K j ∧
      ∀ c, inCoset m c → (∀g, Bruhat (right c g) c) →
        ∃ d : ℤ, 1 ≤ d ∧ d ≤ 2*(k+h*m : ℕ)+(m*(2*m+1) : ℕ) ∧
          factorial m^(2*h) ≤ denominator * factorial (2*m+1) *
            normalizeCoeff (D.polynomial D.longest c) ((D.coxLength c : ℤ)-D.coxLength D.longest) d := by
  dsimp only
  obtain ⟨j,lower,upper,bound⟩ := (first_spherical_charges m hm K R L).2.2.2.2 h hh
  refine ⟨j,lower,upper,bound,?_⟩
  intro c hc hmax
  have nonzero : 0 < K j := by
    by_contra! zero
    have positive := Nat.pow_pos (factorial_positive m) (n:=2*h)
    rw [Nat.eq_zero_of_le_zero zero, Nat.mul_zero] at bound
    exact (Nat.not_lt_of_ge bound) positive
  obtain ⟨d,positive,cut,loss⟩ := spherical_to_ordinary m hm D K spherical c hc hmax j nonzero
  refine ⟨d,positive,by omega,?_⟩
  apply bound.trans
  rw [Nat.mul_assoc _ (factorial (2*m+1)) _]
  exact Nat.mul_le_mul_left _ loss

end MuThree.Application.BandRate
