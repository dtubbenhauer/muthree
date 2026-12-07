import Applications.FlagLongest
import Applications.LayeredFlags
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The lower aligned Schubert variety is the fibre of the usual projection
of full to partial flags, retaining the subspaces at the ends of triples.
The result is formulated on the actual intersection dimensions of vector
subspaces, including the final short block. -/
noncomputable section
namespace MuThree.Application.FlagSmoothLower
open PermutationRank FlagLongest Layered

def Cut (D a : ℕ) := a%3=0 ∨ D≤a

private theorem block {D : ℕ} : Blocks (Cut D) (triples D) := by
  intro i
  let a:=3*(i/3)
  refine ⟨a,a+3,Or.inl (by dsimp [a];omega),Or.inl (by dsimp [a];omega),
    by dsimp [a];omega,by dsimp [a];omega,?_⟩
  intro j k aj jk kb
  change reverseBlockValue D k.val<reverseBlockValue D j.val
  have hj:=j.isLt
  have hk:=k.isLt
  dsimp [a] at aj kb
  unfold reverseBlockValue
  omega

private theorem holds {D t : ℕ} (cut : Cut D t) (j : Fin D) :
    (triples D j).val<t ↔ j.val<t := by
  change reverseBlockValue D j.val<t ↔ _
  have hj:=j.isLt
  unfold reverseBlockValue
  rcases cut with h|h <;> omega

private theorem prefix_count (D b : ℕ) :
    (∑i : Fin D,if i.val<b then (1:ℕ) else 0)=min D b := by
  rw [Finset.sum_boole]
  have e : (Finset.univ.filter fun t : Fin D=>t.val<b)=
      (Finset.univ : Finset (Fin (min D b))).map (Fin.castLEEmb (min_le_left _ _)) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    constructor
    · intro h; exact ⟨⟨i.val,lt_min i.isLt h⟩,Fin.ext rfl⟩
    · rintro ⟨j,rfl⟩;exact lt_of_lt_of_le j.isLt (min_le_right _ _)
  rw [e,Finset.card_map,Finset.card_univ,Fintype.card_fin]
  rfl

private theorem rank_cut {D : ℕ} (a b : ℕ) (hb : Cut D b) :
    rank (triples D) a b=min D (min a b) := by
  unfold rank
  rw [←prefix_count]
  apply Finset.sum_congr rfl
  intro i _
  simp only [holds hb,lt_min_iff]

variable (k V : Type) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- A pair of complete flags and its usual relative-position permutation.
Beyond the ambient dimension each flag is the entire space. -/
structure Relative (D : ℕ) where
  F : ℕ→Submodule k V
  E : ℕ→Submodule k V
  increasingF : Monotone F
  increasingE : Monotone E
  dimF (i) : Module.finrank k (F i)=min D i
  dimE (i) : Module.finrank k (E i)=min D i
  fullF (i : ℕ) (h : D ≤ i) : F i=⊤
  fullE (i : ℕ) (h : D ≤ i) : E i=⊤
  w : Perm D
  intersection (i j) : rank w i j=Module.finrank k (F i ⊓ E j : Submodule k V)

theorem schubert_fiber {D : ℕ} (S : Relative k V D) :
    Bruhat S.w (triples D) ↔ ∀m,S.F (3*m)=S.E (3*m) := by
  constructor
  · intro h m
    let b:=3*m
    have cut : Cut D b := Or.inl (by dsimp [b];omega)
    have bound:=h b b
    rw [rank_cut _ _ cut,min_self,S.intersection] at bound
    have l : S.F b ⊓ S.E b=S.F b :=
      Submodule.eq_of_le_of_finrank_le inf_le_left (by simpa only [S.dimF] using bound)
    have r : S.F b ⊓ S.E b=S.E b :=
      Submodule.eq_of_le_of_finrank_le inf_le_right (by simpa only [S.dimE] using bound)
    exact l.symm.trans r
  · intro same
    apply maximal _ _ block (show Blocks (Cut D) (triples D).symm from block)
    intro a ca b cb
    have eqn : S.F a=S.E a := by
      rcases ca with h|h
      · have eqn : a=3*(a/3) := by omega
        conv_lhs => rw [eqn]
        exact (same (a/3)).trans (congrArg S.E eqn.symm)
      · rw [S.fullF _ h,S.fullE _ h]
    rw [S.intersection,eqn,rank_cut _ _ cb]
    rcases le_total a b with le|le
    · rw [inf_eq_left.mpr (S.increasingE le),S.dimE,min_eq_left le]
    · rw [inf_eq_right.mpr (S.increasingE le),S.dimE,min_eq_right le]

end MuThree.Application.FlagSmoothLower
