import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-! Northwest rank coordinates for the Bruhat order on the finite symmetric group.
Positions and values are zero-based, with strict cutoffs in both directions. -/
namespace MuThree.Application.PermutationRank
open scoped BigOperators
abbrev Perm (D : ℕ) := Equiv.Perm (Fin D)

def rank {D : ℕ} (w : Perm D) (r s : ℕ) : ℕ :=
  ∑ t : Fin D, if t.val<r ∧ (w t).val<s then 1 else 0

def Bruhat {D : ℕ} (v w : Perm D) := ∀ i j, rank w i j≤rank v i j
def Strict {D : ℕ} (v w : Perm D) := Bruhat v w ∧ v≠w

def inversions {D : ℕ} (w : Perm D) : ℕ :=
  ∑ i : Fin D, ∑ j : Fin D, if i<j ∧ w j<w i then 1 else 0

theorem inverse_rank {D : ℕ} (w : Perm D) (r s : ℕ) : rank w.symm r s=rank w s r := by
  classical
  unfold rank
  apply Fintype.sum_equiv w.symm
  intro i
  simp [and_comm]

theorem reverse_rank {D : ℕ} (w : Perm D) (r s : ℕ) :
    rank (Fin.revPerm.trans w) r s + rank w (D-r) s = min D s := by
  classical
  unfold rank
  have rev : (∑ t : Fin D, if t.val<r ∧ (Fin.revPerm.trans w t).val<s then 1 else 0) =
      (∑ t : Fin D, if D-r≤t.val ∧ (w t).val<s then 1 else 0) := by
    apply Fintype.sum_equiv Fin.revPerm
    intro i
    have hi := i.isLt
    simp only [Equiv.trans_apply]
    change (if i.val<r ∧ _ then _ else _)=(if D-r≤(Fin.rev i).val ∧ _ then _ else _)
    have cmp : i.val<r ↔ D-r≤(Fin.rev i).val := by rw [Fin.val_rev]; omega
    simp only [←cmp]
  rw [rev,←Finset.sum_add_distrib]
  calc
    _ = ∑ t : Fin D, if (w t).val<s then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      split_ifs <;> omega
    _ = ∑ t : Fin D, if t.val<s then 1 else 0 := by
      apply Fintype.sum_equiv w; intro i; rfl
    _ = _ := by
      rw [Finset.sum_boole]
      have e : (Finset.univ.filter fun t : Fin D => t.val<s) =
          (Finset.univ : Finset (Fin (min D s))).map (Fin.castLEEmb (min_le_left _ _)) := by
        ext i
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
        constructor
        · intro h
          exact ⟨⟨i.val,lt_min i.isLt h⟩,Fin.ext rfl⟩
        · rintro ⟨j,rfl⟩
          exact lt_of_lt_of_le j.isLt (min_le_right _ _)
      rw [e,Finset.card_map,Finset.card_univ,Fintype.card_fin]
      rfl

theorem dual_bruhat {D : ℕ} {x w : Perm D} (h : Bruhat x w) :
    Bruhat (Fin.revPerm.trans w.symm) (Fin.revPerm.trans x.symm) := by
  intro r s
  have a := reverse_rank w.symm r s
  have b := reverse_rank x.symm r s
  rw [inverse_rank] at a b
  have := h s (D-r)
  omega

end MuThree.Application.PermutationRank
