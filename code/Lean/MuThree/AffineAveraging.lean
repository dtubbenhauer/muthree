import Std

namespace MuThree.Affine

/-! Finite coefficient extraction in §7B, Lemma 7B.1. A term of the symmetric
Poincaré polynomial is recorded as (exponent, multiplicity). The coefficient
functions have integer indices so that shifts, including negative ones, are
recorded exactly. -/
abbrev WeightedExponents := List (Int × Nat)

def totalWeight : WeightedExponents → Nat
  | [] => 0
  | (_, w) :: L => w + totalWeight L

def convolution (f : Int → Nat) (z : Int) : WeightedExponents → Nat
  | [] => 0
  | (e,w) :: L => w * f (z - e) + convolution f z L

private theorem max_on (f : α → Nat) (x : α) (xs : List α) :
    ∃ y ∈ x :: xs, ∀ z ∈ x :: xs, f z ≤ f y := by
  induction xs generalizing x with
  | nil => exact ⟨x, by simp, by simp⟩
  | cons t ts ih =>
    obtain ⟨y, hy, hmax⟩ := ih t
    by_cases h : f x ≤ f y
    · refine ⟨y, List.mem_cons_of_mem _ hy, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h
      · exact hmax _ hz
    · refine ⟨x, by simp, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Nat.le_refl _
      · exact Nat.le_trans (hmax _ hz) (by omega)

theorem convolution_le (f : Int → Nat) (z : Int) (L : WeightedExponents) (B : Nat)
    (bound : ∀ t ∈ L, f (z - t.1) ≤ B) :
    convolution f z L ≤ totalWeight L * B := by
  induction L with
  | nil => simp [convolution, totalWeight]
  | cons t ts ih =>
    obtain ⟨e,w⟩ := t
    simp only [convolution, totalWeight, Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (bound (e,w) (by simp)))
      (ih (fun v hv => bound v (List.mem_cons_of_mem _ hv)))

/-- The extraction step of Lemma 7B.1. Apply with f = [v^d]h_C and L the
symmetric finite Weyl Poincaré polynomial of total weight N!. The needed
coefficient comparison in the Hecke algebra is a separate mathematical step. -/
theorem extract_degree (f : Int → Nat) (L : WeightedExponents) (j a A : Nat) (b : Int)
    (hb : b ≤ 0) (hA : 0 < A) (positiveSupport : ∀ d ≤ 0, f d = 0)
    (support : ∀ t ∈ L, -(a : Int) ≤ t.1)
    (comparison : A ≤ convolution f (2 * (j : Int) + b) L) :
    ∃ d : Int, 1 ≤ d ∧ d ≤ 2 * (j : Int) + a ∧ A ≤ totalWeight L * f d := by
  cases L with
  | nil => simp [convolution] at comparison; omega
  | cons v vs =>
    let z : Int := 2 * (j : Int) + b
    obtain ⟨t, ht, hmax⟩ := max_on (fun t : Int × Nat => f (z - t.1)) v vs
    have h := Nat.le_trans comparison (convolution_le f z (v :: vs) _ hmax)
    have ht' := support t ht
    refine ⟨z - t.1, ?_, by dsimp [z]; omega, h⟩
    by_cases hd : z - t.1 ≤ 0
    · have hn := positiveSupport _ hd
      simp [hn] at h
      omega
    · omega

end MuThree.Affine
