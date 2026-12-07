import Applications.LayeredFlags
import Applications.PermutationRank

/-! The fixed prefix gives a convex Bruhat interval. We establish the
rank comparisons and the constant difference in inversion numbers in the
coordinates of the actual two symmetric groups. -/
noncomputable section
namespace MuThree.Application.Layered
open MuThree.Application.PermutationRank
open scoped BigOperators

def unusedCut (D s : ℕ) : ℕ :=
  if s≤3*(D/3) then s else max (3*(D/3)) (s-(3-D%3))

theorem unused_lt (D r s : ℕ) : unusedVal D r<s ↔ r<unusedCut D s := by
  unfold unusedVal unusedCut
  split <;> split <;> omega

theorem unused_inverse (D i : ℕ) : unusedCut D (unusedVal D i)=i := by
  unfold unusedVal unusedCut
  split <;> split <;> omega

def prefixRank (k D : ℕ) (f : D≤3*k) (r s : ℕ) :=
  ∑ a : Fin (3*k-D), if a.val<r ∧ (layered k (shuffle f (.inl a))).val<s then 1 else 0

theorem pad_rank (k D : ℕ) (f : D≤3*k) (v : Perm D) (r s : ℕ) :
    rank (pad k D f v) r s=prefixRank k D f r s + rank v (r-(3*k-D)) (unusedCut D s) := by
  classical
  unfold rank
  rw [←Equiv.sum_comp (shuffle f),Fintype.sum_sum_type]
  congr 1
  · simp only [Function.comp_apply,shuffle_left,fixed_prefix,prefixRank]
  · apply Finset.sum_congr rfl
    intro j hj
    simp only [shuffle_right,tail_order,unused_lt]
    change (if 3*k-D+j.val<r ∧ _ then _ else _) = _
    split_ifs <;> omega

theorem pad_bruhat (k D : ℕ) (f : D≤3*k) (x y : Perm D) :
    Bruhat (pad k D f x) (pad k D f y) ↔ Bruhat x y := by
  constructor
  · intro h r s
    have q := h (3*k-D+r) (unusedVal D s)
    simpa only [pad_rank,Nat.add_sub_cancel_left,unused_inverse,Nat.add_le_add_iff_left] using q
  · intro h r s
    simpa only [pad_rank,Nat.add_le_add_iff_left] using h (r-(3*k-D)) (unusedCut D s)

private def prefixInv (k D : ℕ) (f : D≤3*k) (a : Fin (3*k-D)) :=
  (∑ b : Fin (3*k-D), if a<b ∧ layered k (shuffle f (.inl b))<layered k (shuffle f (.inl a))
    then 1 else 0) + (∑ b : Fin D, if unusedVal D b.val < (layered k (shuffle f (.inl a))).val
    then 1 else 0)

theorem pad_length (k D : ℕ) (f : D≤3*k) (v : Perm D) :
    inversions (pad k D f v) = (∑ a, prefixInv k D f a) + inversions v := by
  classical
  have lr (a : Fin (3*k-D)) (b : Fin D) : shuffle f (.inl a)<shuffle f (.inr b) := by
    change a.val<3*k-D+b.val
    have := a.isLt; omega
  have ll (a b : Fin (3*k-D)) : shuffle f (.inl a)<shuffle f (.inl b) ↔ a<b := Iff.rfl
  have rr (a b : Fin D) : shuffle f (.inr a)<shuffle f (.inr b) ↔ a<b := by
    change 3*k-D+a.val < 3*k-D+b.val ↔ _
    exact Nat.add_lt_add_iff_left
  have cmp (a b : Fin D) :
      pad k D f v (shuffle f (.inr a))<pad k D f v (shuffle f (.inr b)) ↔ v a<v b := by
    change (pad k D f v (shuffle f (.inr a))).val < (pad k D f v (shuffle f (.inr b))).val ↔ _
    rw [shuffle_right,shuffle_right,tail_order,tail_order]
    exact (unused_strict D).lt_iff_lt
  unfold inversions
  rw [←Equiv.sum_comp (shuffle f),Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro a _
    rw [←Equiv.sum_comp (shuffle f),Fintype.sum_sum_type]
    simp only [ll,lr,fixed_prefix,true_and,prefixInv]
    congr 1
    apply Fintype.sum_equiv v
    intro b
    change (if (pad k D f v (shuffle f (.inr b))).val<_ then _ else _) = _
    simp only [shuffle_right,tail_order]
  · apply Finset.sum_congr rfl
    intro a _
    rw [←Equiv.sum_comp (shuffle f),Fintype.sum_sum_type]
    have rl (b : Fin (3*k-D)) : ¬shuffle f (.inr a)<shuffle f (.inl b) := not_lt_of_ge (lr b a).le
    simp only [rl,false_and,↓reduceIte,Finset.sum_const_zero,zero_add,rr,cmp]

end MuThree.Application.Layered
