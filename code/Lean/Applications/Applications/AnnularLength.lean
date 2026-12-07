import Applications.Comparison
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MuThree.Application.AnnularLength
open Affine Affine.Windows

/-- One pair in the standard affine inversion formula. For `i < j`,
`⌊(w(j)-w(i))/N⌋` is the difference of the two windings, decreased by one
exactly when the difference of the residues is negative. -/
def pairLength {N : ℕ} (w : Window N) (x : Fin N × Fin N) : ℕ :=
  if x.1 < x.2 then
    (w.winding x.2 - w.winding x.1 - (if w.residue.f x.2 < w.residue.f x.1 then 1 else 0)).natAbs
  else 0

theorem pairLength_eq_floor {N : ℕ} (w : Window N) (i j : Fin N) (hij : i < j) :
    pairLength w (i,j) = ((Windows.entry w j - Windows.entry w i) / (N : ℤ)).natAbs := by
  let r : ℤ := (w.residue.f j).val - ((w.residue.f i).val : ℤ)
  have ri := (w.residue.f i).isLt
  have rj := (w.residue.f j).isLt
  have pos : (0 : ℤ) < N := by omega
  have lo : -(N : ℤ) < r := by dsimp [r]; omega
  have hi : r < N := by dsimp [r]; omega
  have diff : Windows.entry w j - Windows.entry w i = r + N*(w.winding j - w.winding i) := by
    unfold Windows.entry r; ring
  rw [diff, Int.add_mul_ediv_left _ _ (by omega)]
  simp only [pairLength, if_pos hij]
  by_cases rev : w.residue.f j < w.residue.f i
  · have neg : r < 0 := by dsimp [r]; exact sub_neg.mpr (by exact_mod_cast rev)
    have carry := Int.add_mul_ediv_left r 1 (ne_of_gt pos)
    rw [mul_one, Int.ediv_eq_zero_of_lt (by omega) (by omega)] at carry
    rw [if_pos rev]; congr 1; omega
  · have nn : 0 ≤ r := by dsimp [r]; apply sub_nonneg.mpr; exact_mod_cast le_of_not_gt rev
    rw [if_neg rev, Int.ediv_eq_zero_of_lt nn hi]; simp

/-- The usual affine inversion formula, stated for all windows. -/
def WindowLengthFormula {m : ℕ} (D : KLWindows m) : Prop :=
  ∀ w, D.coxLength w = ∑ x, pairLength w x

private theorem winding_bounds (hm : 2 ≤ m) (i : Fin (2*m+1)) :
    (i.val : ℤ) - m - 1 ≤ (Weight.uWindow m hm).winding i ∧
    (Weight.uWindow m hm).winding i ≤ (i.val : ℤ) - m + 1 ∧
    -(m : ℤ)+1 ≤ (Weight.uWindow m hm).winding i ∧ (Weight.uWindow m hm).winding i ≤ (m : ℤ)-1 := by
  change _ ≤ lambda m i.rev ∧ lambda m i.rev ≤ _ ∧ _ ≤ lambda m i.rev ∧ lambda m i.rev ≤ _
  have bound := i.isLt
  simp only [lambda, Fin.val_rev]
  split <;> split <;> omega

private theorem pair_upper (hm : 2 ≤ m) (x : Fin (2*m+1) × Fin (2*m+1)) :
    pairLength (Weight.uWindow m hm) x ≤ 2*m+1 := by
  obtain ⟨i,j⟩ := x
  have a := winding_bounds hm i
  have b := winding_bounds hm j
  simp only [pairLength]
  split
  · split <;> omega
  · omega

private def blocks (m : ℕ) : (Fin (m/2) × Fin (m/2)) ↪ (Fin (2*m+1) × Fin (2*m+1)) where
  toFun x := (⟨x.1.val, by have := x.1.isLt; omega⟩, ⟨2*m-m/2+x.2.val, by have := x.2.isLt; omega⟩)
  inj' := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ e
    have a := congrArg (fun x : Fin (2*m+1) × Fin (2*m+1) => x.1.val) e
    have b := congrArg (fun x : Fin (2*m+1) × Fin (2*m+1) => x.2.val) e
    apply Prod.ext <;> apply Fin.ext <;> dsimp at * <;> omega

private theorem pair_lower (hm : 8 ≤ m) (x : Fin (m/2) × Fin (m/2)) :
    m/2 ≤ pairLength (Weight.uWindow m (by omega)) (blocks m x) := by
  let y := blocks m x
  have left : y.1.val = x.1.val := rfl
  have right : y.2.val = 2*m-m/2+x.2.val := rfl
  have hLeft := x.1.isLt
  have hRight := x.2.isLt
  have order : y.1 < y.2 := by change y.1.val < y.2.val; omega
  have a := winding_bounds (by omega : 2 ≤ m) y.1
  have b := winding_bounds (by omega : 2 ≤ m) y.2
  change m/2 ≤ pairLength _ y
  rw [pairLength, if_pos order]
  split <;> omega

/-- The unnumbered assertion at the end of §7A. The explicit bounds give
Θ(N³) for the actual Coxeter-length gap, with N = 2m+1. -/
theorem cubic_gap (hm : 8 ≤ m) (D : KLWindows m) (L : ParabolicLaws m D)
    (lengths : WindowLengthFormula D) :
    let N := 2*m+1
    let gap := D.coxLength (Weight.annularColumn m (by omega)) - D.coxLength D.longest
    N^3 ≤ 125*gap ∧ gap ≤ N^3 := by
  dsimp only
  have large : 2 ≤ m := by omega
  let u := Weight.uWindow m large
  have gap := L.longest_length u (increasing m large)
  rw [reverse_u] at gap
  rw [gap, Nat.add_sub_cancel, lengths]
  change (2*m+1)^3 ≤ 125*∑ x, pairLength u x ∧ (∑ x, pairLength u x) ≤ (2*m+1)^3
  have small : (m/2)^3 ≤ ∑ x, pairLength u x := by
    calc (m/2)^3 = ∑ _ : Fin (m/2) × Fin (m/2), m/2 := by simp; ring
         _ ≤ ∑ x : Fin (m/2) × Fin (m/2), pairLength u (blocks m x) :=
           Finset.sum_le_sum fun x _ => pair_lower hm x
         _ = ∑ x ∈ Finset.univ.map (blocks m), pairLength u x := (Finset.sum_map _ _ _).symm
         _ ≤ ∑ x, pairLength u x := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  constructor
  · have size : 2*m+1 ≤ 5*(m/2) := by omega
    calc (2*m+1)^3 ≤ (5*(m/2))^3 := Nat.pow_le_pow_left size _
         _ = 125*(m/2)^3 := by ring
         _ ≤ _ := Nat.mul_le_mul_left _ small
  · calc (∑ x, pairLength u x) ≤ ∑ _ : Fin (2*m+1) × Fin (2*m+1), (2*m+1) :=
           Finset.sum_le_sum fun x _ => pair_upper large x
         _ = _ := by simp; ring

end MuThree.Application.AnnularLength
