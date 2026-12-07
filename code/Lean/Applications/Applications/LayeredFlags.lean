import Applications.JamesComparison
import MuThree.FlagLabelsAligned
import Mathlib.Data.Finset.Order
import Mathlib.GroupTheory.Perm.Fin

/-! Lemma 4G.1, lines 1883–1909. Prefix positions and the unused values
are separate. In particular the unused values need not be the interval
[0,D) when the first block of the suffix is incomplete. -/
noncomputable section
namespace MuThree.Application.Layered
open MuThree.Application.James
open scoped BigOperators

def reverseBlockValue (D i : ℕ) : ℕ := 3*(i/3)+(min 3 (D-3*(i/3))-1-i%3)

private theorem within {i D : ℕ} (h : i<D) :
    reverseBlockValue D i<D ∧ reverseBlockValue D i/3=i/3 ∧
    reverseBlockValue D i%3=min 3 (D-3*(i/3))-1-i%3 := by
  unfold reverseBlockValue
  omega

def triples (D : ℕ) : Perm D :=
  let f : Fin D → Fin D := fun i => ⟨reverseBlockValue D i.val,(within i.isLt).1⟩
  have inv : Function.Involutive f := by
    intro i
    apply Fin.ext
    change reverseBlockValue D (reverseBlockValue D i.val)=i.val
    have h := within i.isLt
    have b := i.isLt
    unfold reverseBlockValue at *
    omega
  { toFun := f, invFun := f, left_inv := inv, right_inv := inv }

def dual {D : ℕ} (t : Perm D) : Perm D := Fin.revPerm.trans t.symm
def layered (k : ℕ) : Perm (3*k) := dual (triples (3*k))

private theorem oneLine_block (n : ℕ) :
    (FlagLabels.blocks n) = List.ofFn (fun i : Fin (3*n) => reverseBlockValue (3*n) i.val+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [FlagLabels.blocks,ih]
    apply List.ext_getElem
    · simp
    · intro i a b
      by_cases head : i<3*n
      · rw [List.getElem_append_left (by simpa using head),List.getElem_ofFn,List.getElem_ofFn]
        change reverseBlockValue (3*n) i+1=reverseBlockValue (3*(n+1)) i+1
        unfold reverseBlockValue; omega
      · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt head),List.getElem_ofFn]
        simp only [List.length_ofFn] at a b ⊢
        have bound : i<3*(n+1) := by simpa using b
        rcases (show i=3*n ∨ i=3*n+1 ∨ i=3*n+2 by omega) with rfl|rfl|rfl
        all_goals simp [reverseBlockValue] <;> omega

theorem oneLine_triples (D : ℕ) :
    (List.ofFn (fun i : Fin D => ((triples D) i).val+1))=FlagLabels.reversedTriples D := by
  simp only [FlagLabels.reversedTriples,oneLine_block]
  have rem : D%3=0 ∨ D%3=1 ∨ D%3=2 := by omega
  apply List.ext_getElem
  · rcases rem with h|h|h <;> simp [h,FlagLabels.lastBlock] <;> omega
  · intro i a b
    by_cases head : i<3*(D/3)
    · rw [List.getElem_append_left (by simpa using head),List.getElem_ofFn,List.getElem_ofFn]
      change reverseBlockValue D i+1=reverseBlockValue (3*(D/3)) i+1
      unfold reverseBlockValue; omega
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt head),List.getElem_ofFn]
      simp only [List.length_ofFn] at a ⊢
      change reverseBlockValue D i+1=_
      rcases rem with h|h|h
      · omega
      · have ii : i=3*(D/3) := by omega
        simp [h,FlagLabels.lastBlock,ii,reverseBlockValue]; omega
      · rcases (show i=3*(D/3) ∨ i=3*(D/3)+1 by omega) with ii|ii
        all_goals simp [h,FlagLabels.lastBlock,ii,reverseBlockValue] <;> omega

/-- The absolute value of the r-th unused value in increasing order. -/
def unusedVal (D r : ℕ) := if r<3*(D/3) then r else r+(3-D%3)

theorem unused_strict (D : ℕ) : StrictMono (unusedVal D) := by
  intro i j h; unfold unusedVal; split <;> split <;> omega

def suffixPos {D N : ℕ} (fits : D≤N) (j : Fin D) : Fin N :=
  ⟨N-D+j.val,by have := j.isLt; omega⟩

theorem actual_suffix (k D : ℕ) (fits : D≤3*k) (j : Fin D) :
    (layered k (suffixPos fits j)).val=unusedVal D ((dual (triples D)) j).val := by
  change reverseBlockValue (3*k) (Fin.rev (suffixPos fits j)).val
    =unusedVal D (reverseBlockValue D (Fin.rev j).val)
  rw [Fin.val_rev,Fin.val_rev]
  simp only [suffixPos]
  have := j.isLt
  unfold unusedVal reverseBlockValue
  split <;> omega

/-- Relative position coordinates in a prefix cell. Multiplying the
permutation on its suffix permutes only the unused values. -/
def shuffle {N D : ℕ} (fit : D≤N) : Fin (N-D) ⊕ Fin D ≃ Fin N :=
  finSumFinEquiv.trans (finCongr (by omega))

def suffixPerm {N D : ℕ} (fit : D≤N) (t : Perm D) : Perm N :=
  (shuffle fit).symm.trans ((Equiv.sumCongr (Equiv.refl _) t).trans (shuffle fit))

theorem shuffle_right {N D : ℕ} (fit : D≤N) (j : Fin D) :
    shuffle fit (.inr j)=suffixPos fit j := by apply Fin.ext; rfl

theorem shuffle_left {N D : ℕ} (fit : D≤N) (j : Fin (N-D)) :
    (shuffle fit (.inl j)).val=j.val := rfl

theorem suffix_action {N D : ℕ} (fit : D≤N) (t : Perm D) (j : Fin D) :
    suffixPerm fit t (suffixPos fit j)=suffixPos fit (t j) := by
  simp only [←shuffle_right,suffixPerm,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

def prefixChart (k D : ℕ) (fit : D≤3*k) : Perm (3*k) :=
  (suffixPerm fit (dual (triples D)).symm).trans (layered k)

def pad (k D : ℕ) (fit : D≤3*k) (v : Perm D) : Perm (3*k) :=
  (suffixPerm fit v).trans (prefixChart k D fit)

theorem tail_order (k D : ℕ) (fit : D≤3*k) (v : Perm D) (j : Fin D) :
    (pad k D fit v (suffixPos fit j)).val=unusedVal D (v j).val := by
  simp only [pad,prefixChart,Equiv.trans_apply,suffix_action,actual_suffix,Equiv.apply_symm_apply]

theorem fixed_prefix (k D : ℕ) (fit : D≤3*k) (v : Perm D) (j : Fin (3*k-D)) :
    pad k D fit v (shuffle fit (.inl j))=layered k (shuffle fit (.inl j)) := by
  simp [pad,prefixChart,suffixPerm,shuffle_left]

theorem common_upper (k D : ℕ) (fit : D≤3*k) : pad k D fit (dual (triples D))=layered k := by
  apply Equiv.ext
  intro j
  obtain ⟨r,rfl⟩ := (shuffle fit).surjective j
  cases r with
  | inl q => exact fixed_prefix .. 
  | inr q => apply Fin.ext; rw [shuffle_right,tail_order,actual_suffix]

theorem pad_injective (k D : ℕ) (fit : D≤3*k) : Function.Injective (pad k D fit) := by
  intro x y h
  apply Equiv.ext
  intro j
  apply Fin.ext
  apply (unused_strict D).injective
  rw [←tail_order k D fit x j,←tail_order k D fit y j,h]

end MuThree.Application.Layered
