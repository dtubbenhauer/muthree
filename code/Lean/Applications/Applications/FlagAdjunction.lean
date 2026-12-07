import Applications.FlagScalar
import Applications.RankOneForm
import Mathlib.Tactic

/-! The two adjunctions at the closed cell in Lemma 4F.1. The endomorphisms
and maps between differently shifted constants live in the actual additive
cell category. Positive equivariant cohomology is allowed. -/
noncomputable section
namespace MuThree.Application.FlagAdjunction
open CategoryTheory LocalForm
open scoped BigOperators
variable {O C D : Type} [CommRing O] [Category.{0} C] [Category.{0} D]
  [Preadditive C] [Preadditive D] [Linear O C] [Linear O D]
def degree {k l : ℕ} (d : Fin l → ℤ) : Fin k ⊕ Fin l → ℤ
  | .inl _ => 0
  | .inr j => d j

/-- A degree-zero factorization through the actual i^! and i^* complexes.
The two Hom identifications are adjunction followed by their splittings
into shifted constant sheaves. The natural map is specified on every block.
No ideal, generic rank, or vanishing of mixed positive Homs is assumed. -/
structure Cell (S : ℤ → C) (X W : D) {m n : ℕ} (M : Matrix (Fin m) (Fin n) O) where
  moreIn : ℕ
  moreOut : ℕ
  inGrade : Fin moreIn → ℤ
  outGrade : Fin moreOut → ℤ
  inDifferent (j) : inGrade j≠0
  outDifferent (i) : outGrade i≠0
  negative (a b : ℤ) (h : b<a) (f : S a ⟶ S b) : f=0
  scalar : End (S 0) ≃ₗ[O] O
  scalar_id : scalar (𝟙 _)=1
  closedEnd : End X ≃ₗ[O] End (S 0)
  closed_id : closedEnd (𝟙 X)=𝟙 _
  adjIn : (X ⟶ W) ≃ ((j : Fin n ⊕ Fin moreIn) → (S 0 ⟶ S (degree inGrade j)))
  adjOut : (W ⟶ X) ≃ ((i : Fin m ⊕ Fin moreOut) → (S (degree outGrade i) ⟶ S 0))
  component (i : Fin m ⊕ Fin moreOut) (j : Fin n ⊕ Fin moreIn) :
    S (degree inGrade j) ⟶ S (degree outGrade i)
  middle (i j) : component (.inl i) (.inl j)=M i j • 𝟙 (S 0)
  compose (u : X ⟶ W) (v : W ⟶ X) :
    closedEnd (u ≫ v) = ∑i, ∑j,adjIn u j ≫ component i j ≫ adjOut v i

variable {m n : ℕ} {S : ℤ → C} {X W : D} (M : Matrix (Fin m) (Fin n) O)
  (A : Cell S X W M)

include A in
/-- The two shifted-coordinate adjunctions identify the actual scalar
composition ideal with the entry ideal of the middle map. Each entry, in
both directions, is tested using the corresponding individual basis maps. -/
theorem cell_ideal :
    Ideal.span (FlagScalar.compositeScalars (O:=O) X W) = entryIdeal M := by
  classical
  apply le_antisymm <;> apply Ideal.span_le.mpr
  · rintro r ⟨u,v,eq⟩
    have picture := A.compose u v
    have eqn := congrArg A.scalar picture
    rw [eq,map_smul,A.closed_id,map_smul,A.scalar_id,smul_eq_mul,mul_one] at eqn
    rw [eqn,map_sum]
    apply Ideal.sum_mem; intro i _
    rw [map_sum]
    apply Ideal.sum_mem; intro j _
    by_cases a : degree A.inGrade j < 0
    · simp [A.negative _ _ a (A.adjIn u j)]
    by_cases b : degree A.outGrade i < degree A.inGrade j
    · simp [A.negative _ _ b (A.component i j)]
    by_cases c : 0 < degree A.outGrade i
    · simp [A.negative _ _ c (A.adjOut v i)]
    have di : degree A.outGrade i=0 := by omega
    have dj : degree A.inGrade j=0 := by omega
    cases i with
    | inr i => exact (A.outDifferent i di).elim
    | inl i =>
      cases j with
      | inr j => exact (A.inDifferent j dj).elim
      | inl j =>
        let f : End (S 0) := A.adjIn u (.inl j)
        let g : End (S 0) := A.adjOut v (.inl i)
        change A.scalar (f ≫ A.component (.inl i) (.inl j) ≫ g) ∈ entryIdeal M
        rw [A.middle,Linear.smul_comp,Linear.comp_smul,map_smul]
        apply Ideal.mul_mem_right
        exact Ideal.subset_span ⟨(i,j),rfl⟩
  · rintro _ ⟨⟨i,j⟩,rfl⟩
    let v : (i' : Fin m ⊕ Fin A.moreOut) → (S (degree A.outGrade i') ⟶ S 0)
      | .inl i' => if i'=i then 𝟙 _ else 0
      | .inr _ => 0
    let u : (j' : Fin n ⊕ Fin A.moreIn) → (S 0 ⟶ S (degree A.inGrade j'))
      | .inl j' => if j'=j then 𝟙 _ else 0
      | .inr _ => 0
    apply Ideal.subset_span
    refine ⟨A.adjIn.symm u,A.adjOut.symm v,A.closedEnd.injective ?_⟩
    rw [A.compose,map_smul,A.closed_id]
    simp only [Equiv.apply_symm_apply]
    rw [Finset.sum_eq_single (.inl i),Finset.sum_eq_single (.inl j)]
    · simp [u,v,A.middle]
    · intro b _ ne
      cases b with
      | inr k => simp [u]
      | inl k => simp [u,show k≠j from fun eq=>ne (congrArg Sum.inl eq)]
    · simp
    · intro b _ ne
      cases b with
      | inr k => simp [v]
      | inl k => simp [v,show k≠i from fun eq=>ne (congrArg Sum.inl eq)]
    · simp

end MuThree.Application.FlagAdjunction
