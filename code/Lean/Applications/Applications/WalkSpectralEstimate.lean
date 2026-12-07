import Applications.PathSpectrum

/-! Transport the sine-vector inequality to the independently enumerated
bounded fillings. Includes the fixed-h displayed formula preceding the
asymptotic conclusion of manuscript Lemma 7C.4. -/
noncomputable section
namespace MuThree.Application.PathSpectrum
open MuThree.Affine MuThree.Affine.Walks
open scoped BigOperators Matrix

def heightAt (h : ℕ) (i : Index h) : ℤ := (i.val:ℤ)-h

private theorem zero_outside (h n : ℕ) (x y : ℤ) (out : x< -(h:ℤ) ∨ (h:ℤ)<x) :
    pathPower h x y n=0 := by
  cases n <;> simp only [pathPower] <;> split <;> omega

theorem powers_count (h k : ℕ) (a b : Index h) :
    ((adj h)^k) a b=(pathPower h (heightAt h a) (heightAt h b) k : ℝ) := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero,Matrix.one_apply,pathPower]
    have inside := a.isLt
    have eqn : heightAt h a=heightAt h b ↔ a=b := by simp [heightAt,Fin.ext_iff]
    have low : -(h:ℤ)≤heightAt h a := by dsimp [heightAt]; omega
    have high : heightAt h a≤h := by dsimp [heightAt]; omega
    simp [low,high,eqn]
  | succ k ih =>
    have ai := a.isLt
    rw [pow_succ',pathPower]
    have low : -(h:ℤ)≤heightAt h a := by dsimp [heightAt]; omega
    have high : heightAt h a≤h := by dsimp [heightAt]; omega
    rw [if_pos ⟨low,high⟩,Nat.cast_add]
    change (adj h *ᵥ (fun i=> (adj h^k) i b)) a=_
    rw [neighbor_sum]
    congr 1
    · split
      · rename_i ht
        rw [ih]
        congr 2
        simp [heightAt]; ring
      · rename_i fail
        rw [zero_outside h k _ _ (Or.inr (by dsimp [heightAt];omega)),Nat.cast_zero]
    · split
      · rename_i ht
        rw [ih]
        congr 2
        simp [heightAt,Nat.cast_sub ht]; ring
      · rename_i fail
        rw [zero_outside h k _ _ (Or.inl (by dsimp [heightAt];omega)),Nat.cast_zero]

theorem return_bound (h k : ℕ) : gamma h^(2*k)≤((h:ℝ)+1)*(pathPower h 0 0 (2*k):ℝ) := by
  have bound := central_bound h k
  rw [powers_count] at bound
  simpa [middle,heightAt] using bound

theorem spectral_product (h n : ℕ) :
    gamma h^(n*(n+1))≤((h:ℝ)+1)^n*(familySize h (n+1):ℝ) := by
  induction n with
  | zero => simp [familySize,pathPower]
  | succ n ih =>
    have edge := return_bound h (n+1)
    have sq : 0 ≤ gamma h^(2*(n+1)) := by rw [Nat.mul_comm,pow_mul]; positivity
    have bound := mul_le_mul ih edge sq (by positivity)
    rw [show (n+1)*(n+1+1)=n*(n+1)+2*(n+1) by ring,pow_add]
    convert bound using 1
    simp only [familySize,Nat.cast_mul,pow_succ]
    ring

theorem fixed_height (m h : ℕ) (hm : 2≤m) (hh : 1≤h) (D : Windows.KLWindows m)
    (K : ℕ→ℕ) (nr : NR_charge_formula m K) (spherical : Windows.NR_spherical D K)
    (c : Windows.Window (2*m+1)) (coset : Windows.inCoset m c)
    (longest : ∀g,Windows.Bruhat (Windows.right c g) c) :
    ∃ d : ℤ, 1≤d ∧ d≤((2*h+1)*(m*(2*m+1)):ℕ) ∧
      gamma h^((m-1)*(m-2)) ≤ ((h:ℝ)+1)^(m-2)*(h*(m*(2*m+1))+1:ℕ)*
      (Windows.factorial (2*m+1):ℝ)*
      (Windows.normalizeCoeff (D.polynomial D.longest c) ((D.coxLength c:ℤ)-D.coxLength D.longest) d:ℝ) := by
  obtain ⟨d,lo,cut,coeff⟩ := bounded_walk_coefficient m h hm hh D K nr spherical c coset longest
  have family := spectral_product h (m-2)
  rw [show m-2+1=m-1 by omega,Nat.mul_comm (m-2)] at family
  refine ⟨d,lo,cut,family.trans ?_⟩
  have q := mul_le_mul_of_nonneg_left (show (familySize h (m-1):ℝ)≤
      ((h*(m*(2*m+1))+1:ℕ):ℝ)*(Windows.factorial (2*m+1):ℝ)*
      (Windows.normalizeCoeff (D.polynomial D.longest c) ((D.coxLength c:ℤ)-D.coxLength D.longest) d:ℝ) by
      exact_mod_cast coeff) (show 0≤((h:ℝ)+1)^(m-2) by positivity)
  simpa only [mul_assoc] using q

end MuThree.Application.PathSpectrum
