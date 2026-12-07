import Applications.FlagLongest
import MuThree.FlagLabelsTableaux
import Mathlib.Tactic

/-! Within a partially refined flag cell the longest representative
uses decreasing positions and decreasing values in every block. A
single transposition witnesses the failure of maximality if a pair
in one block violates this ordering. -/
namespace MuThree.Application.FlagLongest
open PermutationRank

def entry {D : ℕ} (w : Perm D) (r s : ℕ) (i : Fin D) :=
  if i.val<r ∧ (w i).val<s then 1 else 0
def switched {D : ℕ} (w : Perm D) (i j : Fin D) := (Equiv.swap i j).trans w

private theorem deletion {D : ℕ} (f : Fin D → ℕ) (i j : Fin D) (ne : i≠j) :
    (∑t,f t)= (∑t∈(Finset.univ.erase i).erase j,f t)+f j+f i := by
  have h := Finset.sum_erase_add (s:=Finset.univ) f (Finset.mem_univ i)
  rw [←h,Finset.sum_erase_add _ _ (by simp [ne.symm] : j∈Finset.univ.erase i)]

theorem swap_rank {D : ℕ} (w : Perm D) (i j : Fin D) (ne : i≠j) (r s : ℕ) :
    rank (switched w i j) r s + entry w r s i + entry w r s j =
    rank w r s + entry (switched w i j) r s i + entry (switched w i j) r s j := by
  change (∑t,entry _ _ _ t)+_+_=(∑t,entry _ _ _ t)+_+_
  rw [deletion _ i j ne,deletion (entry w _ _) i j ne]
  have stable : (∑t∈(Finset.univ.erase i).erase j,entry (switched w i j) r s t) =
      ∑t∈(Finset.univ.erase i).erase j,entry w r s t := by
    apply Finset.sum_congr rfl; intro t ht
    simp only [Finset.mem_erase,Finset.mem_univ,and_true] at ht
    simp [entry,switched,Equiv.swap_apply_of_ne_of_ne ht.2 ht.1]
  rw [stable]
  omega

def Maximal {D : ℕ} (right left : ℕ → Prop) (w : Perm D) :=
  ∀v : Perm D, SameFlags right left v w → Bruhat v w

/-- Constancy of cut membership is the definition of belonging to one
partial-flag increment, including the first and last increment. -/
theorem descending {D : ℕ} {right left : ℕ → Prop} (w : Perm D) (largest : Maximal right left w)
    (i j : Fin D) (lt : i < j) (block : ∀r,right r → (i.val<r ↔ j.val<r)) : w j<w i := by
  by_contra! le
  have ne : i≠j := ne_of_lt lt
  have different := w.injective.ne ne
  have strict : (w i).val<(w j).val := by
    have less : w i<w j := lt_of_le_of_ne le different
    exact less
  have same : SameFlags right left (switched w i j) w := by
    intro r hr s _
    change rank ((Equiv.swap i j).trans w) r s=rank w r s
    have h := swap_rank w i j ne r s
    have cmp := block r hr
    simp only [entry,switched,Equiv.trans_apply,Equiv.swap_apply_left,Equiv.swap_apply_right] at h
    by_cases ci : i.val<r
    · have cj := cmp.mp ci
      simp only [ci,cj,true_and] at h; omega
    · have cj : ¬ (j.val < r) := fun z=>ci (cmp.mpr z)
      simp [ci,cj] at h
      exact h
  have bound := largest _ same (i.val+1) ((w i).val+1)
  have rel := swap_rank w i j ne (i.val+1) ((w i).val+1)
  have ir : ¬ (j.val < i.val+1) := by have : i.val<j.val:=lt; omega
  have value : ¬ ((w j).val < (w i).val+1) := by omega
  unfold switched at bound
  simp only [entry,switched,Equiv.trans_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,
    Nat.lt_succ_self,ir,value,and_false,true_and,false_and,if_true,if_false] at rel
  omega

theorem max_inverse {D : ℕ} {right left : ℕ → Prop} (w : Perm D) (largest : Maximal right left w) :
    Maximal left right w.symm := by
  intro v hv r s
  have same : SameFlags right left v.symm w := by
    intro a ha b hb
    have h := hv b hb a ha
    simpa [inverse_rank] using h
  have result := largest _ same s r
  simpa [inverse_rank] using result

def word {D : ℕ} (w : Perm D) : List ℕ := (List.finRange D).map (fun t=>(w t).val+1)

theorem word_perm {D : ℕ} (w : Perm D) : (word w).Perm (List.range' 1 D) := by
  have eqn : (List.range' 1 D) = (List.finRange D).map (fun i => i.val+1) := by
    apply List.ext_getElem; simp
    intro i hi hj; simp [List.getElem_range']; omega
  rw [eqn,word]
  have perm : ((List.finRange D).map w).Perm (List.finRange D) := by
    rw [List.perm_ext_iff_of_nodup]
    · intro a; constructor
      · intro _; simp
      · intro _; exact List.mem_map.mpr ⟨w.symm a,by simp,by simp⟩
    · exact List.Nodup.map w.injective (List.nodup_finRange _)
    · exact List.nodup_finRange _
  simpa [List.map_map,Function.comp_def] using perm.map (fun i => i.val+1)

theorem decreases {D : ℕ} {left right : ℕ→Prop} (w : Perm D) (largest : Maximal right left w)
    (π : ℕ→ℕ) (cuts : ∀i j : Fin D,π (i.val+1)=π (j.val+1) → ∀r,left r → (i.val<r ↔ j.val<r)) :
    (word w).Pairwise (fun a b=>π a=π b → b<a) := by
  apply List.pairwise_iff_getElem.mpr
  intro a b ha hb lt eqn
  simp only [word,List.length_map,List.length_finRange] at ha hb
  let i : Fin D := ⟨a,ha⟩
  let j : Fin D := ⟨b,hb⟩
  have same : π ((w i).val+1)=π ((w j).val+1) := by simpa [word,i,j] using eqn
  have d : w j < w i := by
    by_contra! le
    have neq : w i ≠ w j := w.injective.ne (Fin.ne_of_val_ne (Nat.ne_of_lt lt))
    have more := descending w.symm (max_inverse _ largest) (w i) (w j) (lt_of_le_of_ne le neq) (cuts _ _ same)
    have bad : j < i := by simpa using more
    exact Nat.not_lt_of_ge lt.le (show b<a from bad)
  have result := Nat.succ_lt_succ (show (w j).val < (w i).val from d)
  simpa [word,i,j] using result

end MuThree.Application.FlagLongest
