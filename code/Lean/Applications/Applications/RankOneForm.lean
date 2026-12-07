import Mathlib.Data.Matrix.Rank
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Tactic

/-! The rank-one Smith step in Lemma 4F.1. Work over any valuation
domain embedded in a field, in particular over the p-adic integers.
Take the rank of the actual scalar-extended matrix. -/
noncomputable section
namespace MuThree.Application.LocalForm
open scoped BigOperators
open Matrix

variable {R K ι κ : Type} [CommRing R] [IsDomain R] [Field K]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def entryIdeal (M : Matrix ι κ R) : Ideal R := Ideal.span (Set.range (fun z : ι×κ=>M z.1 z.2))

omit [IsDomain R] in
private theorem leastFactor {α : Type} [DecidableEq α] (v : α→R) (total : ∀a b : R,a∣b ∨ b∣a)
    (s : Finset α) (ne : s.Nonempty) : ∃i∈s, ∀j∈s, v i∣v j := by
  induction s using Finset.induction_on with
  | empty => simp at ne
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · exact ⟨a,by simp,by simp⟩
    obtain ⟨b,hb,least⟩ := ih hs
    rcases total (v a) (v b) with hab|hba
    · refine ⟨a,by simp,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|mem
      · exact dvd_refl _
      · exact hab.trans (least j mem)
    · refine ⟨b,Finset.mem_insert_of_mem hb,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|mem
      · exact hba
      · exact least j mem

omit [Fintype ι] [DecidableEq ι] in
private theorem field_factor (A : Matrix ι κ K) (one : A.rank=1) :
    ∃v : ι→K, ∃w : κ→K, ∀i j,A i j=v i*w j := by
  obtain ⟨v,_,generates⟩ := (finrank_eq_one_iff').mp one
  have column (j : κ) : A.col j ∈ LinearMap.range A.mulVecLin :=
    ⟨Pi.single j 1,by simp [Matrix.mulVecLin_apply]⟩
  choose w hw using (fun j=>generates ⟨_,column j⟩)
  refine ⟨v.1,w,?_⟩
  intro i j
  have eq := congrArg (fun z : LinearMap.range A.mulVecLin => z.1 i) (hw j)
  simpa [mul_comm] using eq.symm

/-- The integral decomposition comes from one actual entry of the
matrix and the determinant equalities forced by generic rank one. -/
theorem integral_pivot (M : Matrix ι κ R) (f : R→+*K) (inj : Function.Injective f)
    (total : ∀a b : R,a∣b ∨ b∣a) (one : (M.map f).rank=1) :
    ∃i j, M i j≠0 ∧ entryIdeal M=Ideal.span {M i j} ∧
      ∃u : ι→R, ∃v : κ→R, u i=1 ∧ v j=1 ∧ ∀k l, M k l=u k*M i j*v l := by
  classical
  have nz : ∃i j,M i j≠0 := by
    by_contra! h
    have zero : M=0 := Matrix.ext h
    rw [zero] at one
    simp at one
  obtain ⟨k,l,hkl⟩ := nz
  obtain ⟨⟨i,j⟩,_,least⟩ := leastFactor (fun z : ι×κ=>M z.1 z.2) total Finset.univ
    ⟨(k,l),Finset.mem_univ _⟩
  have hd (a b) := least (a,b) (Finset.mem_univ _)
  have d0 : M i j≠0 := by intro h;have := hd k l;simp [h] at this;contradiction
  have span : entryIdeal M=Ideal.span {M i j} := by
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨⟨a,b⟩,rfl⟩;exact Ideal.mem_span_singleton.mpr (hd a b)
    · rintro t (rfl : t=M i j);exact Ideal.subset_span ⟨(i,j),rfl⟩
  choose u hu using fun a=>hd a j
  choose v hv using fun b=>hd i b
  refine ⟨i,j,d0,span,u,v,?_,?_,?_⟩
  · exact mul_left_cancel₀ d0 (by simpa using (hu i).symm)
  · exact mul_left_cancel₀ d0 (by simpa using (hv j).symm)
  · intro a b
    obtain ⟨x,y,xy⟩ := field_factor (M.map f) one
    have cross : M i j*M a b=M a j*M i b := inj (by
      simp only [map_mul]
      change M.map f i j*M.map f a b=M.map f a j*M.map f i b
      simp_rw [xy];ring)
    apply mul_left_cancel₀ d0
    rw [cross,hu a,hv b]
    ring

private def rowCoord (i : ι) (w x : ι→R) (k : ι) := if k=i then x k else x k + w k*x i

private def rowEquiv (i : ι) (w : ι→R) : (ι→R) ≃ₗ[R] (ι→R) where
  toFun := rowCoord i w
  invFun := rowCoord i (-w)
  left_inv x := by ext k;by_cases h : k=i <;> simp [rowCoord,h]
  right_inv x := by ext k;by_cases h : k=i <;> simp [rowCoord,h]
  map_add' x y := by ext k;by_cases h : k=i <;> simp [rowCoord,h];ring
  map_smul' r x := by ext k;by_cases h : k=i <;> simp [rowCoord,h];ring

private def other (j : κ) (w x : κ→R) := ∑k∈Finset.univ.erase j,w k*x k
private def colCoord (j : κ) (w x : κ→R) (k : κ) := if k=j then x k+other j w x else x k

omit [IsDomain R] in
private theorem other_col (j : κ) (w u x : κ→R) : other j w (colCoord j u x)=other j w x := by
  apply Finset.sum_congr rfl;intro k hk
  simp [colCoord,(Finset.mem_erase.mp hk).1]

omit [IsDomain R] in
private theorem other_neg (j : κ) (w x : κ→R) : other j (-w) x = -other j w x := by
  unfold other
  simp only [Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]

private def colEquiv (j : κ) (w : κ→R) : (κ→R) ≃ₗ[R] (κ→R) where
  toFun := colCoord j w
  invFun := colCoord j (-w)
  left_inv x := by
    ext k;by_cases h : k=j
    · subst k
      rw [colCoord,if_pos rfl,other_col,colCoord,if_pos rfl,other_neg];ring
    · simp [colCoord,h]
  right_inv x := by
    ext k;by_cases h : k=j
    · subst k
      rw [colCoord,if_pos rfl,other_col,colCoord,if_pos rfl,other_neg];ring
    · simp [colCoord,h]
  map_add' x y := by ext k;by_cases h : k=j <;> simp [colCoord,h,other,mul_add,Finset.sum_add_distrib];ring
  map_smul' r x := by
    ext k;by_cases h : k=j
    · subst k
      change colCoord j w (r • x) j = r*(colCoord j w x j)
      simp only [colCoord,ite_true,other,Pi.smul_apply,smul_eq_mul,mul_add,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl;intro i _;ring
    · simp [colCoord,h]

/-- In integral bases the matrix has just one nonzero Smith entry, a
generator of its original entry ideal. The two coordinate changes are
explicit invertible linear maps over the ground ring. -/
theorem smith_rank_one (M : Matrix ι κ R) (f : R→+*K) (inj : Function.Injective f)
    (total : ∀a b : R,a∣b ∨ b∣a) (one : (M.map f).rank=1) :
    ∃i j d, d≠0 ∧ entryIdeal M=Ideal.span {d} ∧
      ∃Q : (ι→R) ≃ₗ[R] (ι→R), ∃P : (κ→R) ≃ₗ[R] (κ→R),
        ∀x k, Q (M.mulVec x) k=if k=i then d*(P x j) else 0 := by
  obtain ⟨i,j,nonzero,ideal,u,v,ui,vj,eq⟩ := integral_pivot M f inj total one
  refine ⟨i,j,M i j,nonzero,ideal,rowEquiv i (-u),colEquiv j v,?_⟩
  intro x k
  have val (b : ι) : M.mulVec x b=u b*M i j*(∑l,v l*x l) := by
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro l _
    rw [eq b l];ring
  change rowCoord i (-u) (M.mulVec x) k=if k=i then M i j*colCoord j v x j else 0
  by_cases h : k=i
  · subst k
    simp only [rowCoord,colCoord,ite_true,val,ui,one_mul,other]
    congr 1
    have s := Finset.sum_erase_add (s:=Finset.univ) (fun l=>v l*x l) (Finset.mem_univ j)
    simpa [vj,add_comm] using s.symm
  · simp [rowCoord,h,val,ui];ring

def composite (M : Matrix ι κ R) (y : ι→R) (x : κ→R) := ∑i,y i*(M.mulVec x i)

def scalarIdeal (M : Matrix ι κ R) : Ideal R :=
  Ideal.span (Set.range (fun z : (ι→R)×(κ→R)=>composite M z.1 z.2))

omit [IsDomain R] in
/-- Bilinear composites over the cell generate exactly the matrix entry
ideal, including rectangular costalk-to-stalk maps. -/
theorem composite_ideal (M : Matrix ι κ R) : scalarIdeal M=entryIdeal M := by
  apply le_antisymm <;> apply Ideal.span_le.mpr
  · rintro _ ⟨⟨y,x⟩,rfl⟩
    apply Ideal.sum_mem
    intro i _
    apply Ideal.mul_mem_left
    change ∑ j,M i j*x j ∈ entryIdeal M
    apply Ideal.sum_mem
    intro j _
    apply Ideal.mul_mem_right
    exact Ideal.subset_span ⟨(i,j),rfl⟩
  · rintro _ ⟨⟨i,j⟩,rfl⟩
    apply Ideal.subset_span
    refine ⟨(Pi.single i 1,Pi.single j 1),?_⟩
    simp [composite,Pi.single_apply]

/-- The p-adic integral bases give a single nonzero diagonal entry.
Its association class is that of the scalar ideal generator. -/
theorem padic_smith (p : ℕ) [Fact p.Prime] (M : Matrix ι κ ℤ_[p]) (s : ℤ_[p])
    (one : (M.map (algebraMap ℤ_[p] ℚ_[p])).rank=1) (image : scalarIdeal M=Ideal.span {s}) :
    ∃i j d, d≠0 ∧ Associated d s ∧
      ∃Q : (ι→ℤ_[p])≃ₗ[ℤ_[p]](ι→ℤ_[p]), ∃P : (κ→ℤ_[p])≃ₗ[ℤ_[p]](κ→ℤ_[p]),
        ∀x k, Q (M.mulVec x) k=if k=i then d*(P x j) else 0 := by
  obtain ⟨i,j,d,nonzero,eq,rest⟩ := smith_rank_one M _ (IsFractionRing.injective _ _) ValuationRing.dvd_total one
  exact ⟨i,j,d,nonzero,Ideal.span_singleton_eq_span_singleton.mp (eq.symm.trans ((composite_ideal M).symm.trans image)),rest⟩

end MuThree.Application.LocalForm
