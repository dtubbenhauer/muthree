import Applications.CyclotomicFoams
import Applications.WordGeneration
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.Data.ZMod.QuotientRing

/-! The comparison on integral lowering words in 4C.1. Rouquier's
highest-weight functor is fully faithful, and its integral diagram map is
already specified on the KLR generators. The existence of an isomorphism
on the full integral endomorphism rings is the conclusion. -/
noncomputable section
namespace MuThree.Application.FoamWordComparison
open CyclotomicFoams CategoryTheory

variable {m n : ℕ} {edge : ℕ → Bool} {β highest : Fin m → ℕ}
abbrev Source (m n : ℕ) (edge : ℕ → Bool) (β highest : Fin m → ℕ) := @CyclotomicFoams.Algebra m n edge β highest
def diagram (t : Gen m n) : Source m n edge β highest := RingQuot.mkRingHom _ (FreeAlgebra.ι ℤ t)

/-- Equality of the action on dots, crossings and word idempotents identifies
the whole algebra map; no unidentified algebra isomorphism is substituted. -/
theorem diagram_ext {R : Type} [Ring R] (f g : Source m n edge β highest →+* R)
    (onGenerators : ∀ t, f (diagram t)=g (diagram t)) : f=g := by
  let π := RingQuot.mkRingHom (@Equation m n edge β highest)
  have eqn : (f.comp π).toIntAlgHom = (g.comp π).toIntAlgHom := by
    apply FreeAlgebra.hom_ext
    funext x
    exact onGenerators x
  apply RingHom.ext
  intro a
  obtain ⟨z,rfl⟩ := RingQuot.mkRingHom_surjective _ a
  exact DFunLike.congr_fun eqn z

/-- An additive functor gives a homomorphism of (total graded)
endomorphism rings. Full faithfulness on graded Hom spaces gives full
faithfulness on their direct sum. -/
def mapEnd {C D : Type} [Category.{0} C] [Category.{0} D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] (X : C) : End X →+* End (F.obj X) where
  toFun := F.map
  map_one' := F.map_id _
  map_zero' := F.map_zero _ _
  map_add' := fun _ _=>F.map_add
  map_mul' a b := F.map_comp b a

/-- The published highest-weight functor between the two fibre categories.
The first realisation identifies the cyclotomic word projective. The
second is coefficient change on the integral endomorphisms of the web
word. Their compatibility is required only on the displayed action
generators, as in Rouquier §4.3.4 and §4.4.3. -/
structure Fibre {R : Type} [Ring R] (g : Gen m n → R) where
  sourceCat : Type
  targetCat : Type
  [cs : Category.{0} sourceCat]
  [ct : Category.{0} targetCat]
  [ps : Preadditive sourceCat]
  [pt : Preadditive targetCat]
  comparison : sourceCat ⥤ targetCat
  [additive : comparison.Additive]
  [full : comparison.Full]
  [faithful : comparison.Faithful]
  word : sourceCat
  fromKLR : Source m n edge β highest →+* End word
  fromFoams : R →+* End (comparison.obj word)
  generators (t : Gen m n) : fromFoams (g t)=comparison.map (fromKLR (diagram t))

attribute [instance] Fibre.cs Fibre.ct Fibre.ps Fibre.pt Fibre.additive Fibre.full Fibre.faithful

section Fibres
variable {R : Type} [Ring R] (g : Gen m n → R)
    (f : Source m n edge β highest →+* R) (onGen : ∀ t, f (diagram t)=g t)
    (F : Fibre (edge:=edge) (β:=β) (highest:=highest) g)

include onGen in
theorem commutes (a : Source m n edge β highest) : F.fromFoams (f a)=F.comparison.map (F.fromKLR a) := by
  apply DFunLike.congr_fun (diagram_ext (F.fromFoams.comp f) ((mapEnd F.comparison F.word).comp F.fromKLR) _) a
  intro t
  simpa [RingHom.comp_apply,onGen,mapEnd] using F.generators t

include onGen in
theorem integral_injective (separates : Function.Injective F.fromKLR) : Function.Injective f := by
  intro a b eqn
  apply separates
  apply F.comparison.map_injective
  rw [←commutes g f onGen F,←commutes g f onGen F,eqn]

/-- The fibre really is the ordinary reduction of the degreewise integral
Hom lattice. Its kernel consists of multiples of p. Only reduction on
the *source* word is required to be onto. -/
structure Residue (p : ℕ) where
  fibre : Fibre (edge:=edge) (β:=β) (highest:=highest) g
  lifts : Function.Surjective fibre.fromKLR
  kernel (r : R) (zero : fibre.fromFoams r=0) : ∃y : R, r=(p:ℤ) • y

include onGen in
theorem integral_surjective [Module.Finite ℤ R]
    (reductions : ∀p : ℕ, p.Prime → Residue (edge:=edge) (β:=β) (highest:=highest) g p) :
    Function.Surjective f := by
  let I := LinearMap.range f.toIntAlgHom.toLinearMap
  suffices full : I=⊤ by
    intro r
    have h : r∈I := by rw [full]; exact Submodule.mem_top
    exact h
  apply WordGeneration.span_from_fibres I
  intro p hp r
  let E := reductions p hp
  let G := E.fibre
  obtain ⟨a,ha⟩ := G.comparison.map_surjective (G.fromFoams r)
  obtain ⟨z,rfl⟩ := E.lifts a
  have hz : G.fromFoams (r-f z)=0 := by rw [map_sub,commutes g f onGen G,ha,sub_self]
  obtain ⟨y,eqn⟩ := E.kernel _ hz
  refine ⟨y,z,?_⟩
  change f z=r-(p:ℤ) • y
  rw [←eqn,sub_sub_cancel]

/-- Injectivity follows on the generic fibre, surjectivity from every prime
fibre. This works without the prior choice of matching integral bases. -/
def integralIso [Module.Finite ℤ R] (separates : Function.Injective F.fromKLR)
    (reductions : ∀p : ℕ, p.Prime → Residue (edge:=edge) (β:=β) (highest:=highest) g p) :
    Source m n edge β highest ≃+* R :=
  RingEquiv.ofBijective f ⟨integral_injective g f onGen F separates,integral_surjective g f onGen reductions⟩
end Fibres

open scoped TensorProduct Pointwise
abbrev ResidueScalar (p : ℕ) := ℤ ⧸ Ideal.span {(p:ℤ)}

def reduce (p : ℕ) {V : Type} [AddCommGroup V] (v : V) : ResidueScalar p ⊗[ℤ] V := 1 ⊗ₜ[ℤ] v

private theorem class_reduce (p : ℕ) {V : Type} [AddCommGroup V] (v : V) :
    TensorProduct.quotTensorEquivQuotSMul V (Ideal.span {(p:ℤ)}) (reduce p v) = Submodule.Quotient.mk v := by
  simpa [reduce] using TensorProduct.quotTensorEquivQuotSMul_mk_tmul (Ideal.span {(p:ℤ)}) (1:ℤ) v

theorem reduce_surjective (p : ℕ) (V : Type) [AddCommGroup V] : Function.Surjective (reduce (V:=V) p) := by
  intro y
  let e := TensorProduct.quotTensorEquivQuotSMul V (Ideal.span {(p:ℤ)})
  obtain ⟨v,hv⟩ := Submodule.mkQ_surjective _ (e y)
  exact ⟨v,e.injective ((class_reduce p v).trans hv)⟩

theorem reduce_kernel (p : ℕ) {V : Type} [AddCommGroup V] (v : V) (h : reduce p v=0) :
    ∃w : V, v=(p:ℤ)•w := by
  have hz := class_reduce p v
  rw [h,map_zero] at hz
  have mem := (Submodule.Quotient.mk_eq_zero _).mp hz.symm
  rw [Submodule.ideal_span_singleton_smul] at mem
  obtain ⟨w,_,eqn⟩ := mem
  exact ⟨w,eqn.symm⟩

/-- In each residue fibre, both word Hom spaces are their usual scalar
extensions from the integral Hom groups. Applying the two coefficient
isomorphisms yields the required surjectivity and kernel, for all primes. -/
structure ScalarFibre {R : Type} [Ring R] (g : Gen m n → R) (p : ℕ) where
  eval : Fibre (edge:=edge) (β:=β) (highest:=highest) g
  sourceBC : ((ResidueScalar p) ⊗[ℤ] (Source m n edge β highest)) ≃+ End eval.word
  targetBC : ((ResidueScalar p) ⊗[ℤ] R) ≃+ End (eval.comparison.obj eval.word)
  sourceOn (x) : sourceBC (reduce p x)=eval.fromKLR x
  targetOn (x) : targetBC (reduce p x)=eval.fromFoams x

def from_scalarFibre {R : Type} [Ring R] {g : Gen m n → R} {p : ℕ}
    (D : ScalarFibre (edge:=edge) (β:=β) (highest:=highest) g p) :
    Residue (edge:=edge) (β:=β) (highest:=highest) g p where
  fibre := D.eval
  lifts x := by
    obtain ⟨v,h⟩ := reduce_surjective p _ (D.sourceBC.symm x)
    exact ⟨v,by rw [←D.sourceOn,h,D.sourceBC.apply_symm_apply]⟩
  kernel x zero := reduce_kernel _ x (D.targetBC.injective ((D.targetOn x).trans (zero.trans D.targetBC.toAddMonoidHom.map_zero.symm)))

/-- The integral diagram action on the actual signed words is an isomorphism.
The source is the rectangular cyclotomic presentation; the target has the
finite integral Hom lattice. Rational injectivity uses freeness (finite
projectivity suffices), and there is no independent fibre-matrix-rank input. -/
def rectangle_word_iso {m n : ℕ} {R T : Type} [Ring R] [Ring T] (r : ℕ) (β : Fin m → ℕ)
    [Module.Finite ℤ R] [Module.Flat ℤ (Source m n (toSink r) β (coefficient r))]
    (q : R →+* T) (inj : Function.Injective q) (g : Gen m n → R)
    (lqr : KLR (fun _=>false) β (q ∘ g)) (facet : Facets (rectangle r) g)
    (F : Fibre (edge:=toSink r) (β:=β) (highest:=coefficient r) (reorient (fun _=>false) (toSink r) g))
    (genericBC : (ℚ ⊗[ℤ] (Source m n (toSink r) β (coefficient r))) ≃+ End F.word)
    (genericOn : ∀ x, genericBC (1 ⊗ₜ[ℤ] x)=F.fromKLR x)
    (modular : ∀ p : ℕ, p.Prime → ScalarFibre (edge:=toSink r) (β:=β) (highest:=coefficient r)
      (reorient (fun _=>false) (toSink r) g) p) :
    Source m n (toSink r) β (coefficient r) ≃+* R := by
  let f := rectangular_action r β q inj g lqr facet
  apply integralIso _ f _ F _ (fun p hp=> from_scalarFibre (modular p hp))
  · intro x
    simp [f,rectangular_action,diagram]
  · intro x y eqn
    apply Algebra.TensorProduct.includeRight_injective (R:=ℤ) (A:=ℚ) (Int.cast_injective (α:=ℚ))
    apply genericBC.injective
    exact (genericOn x).trans (eqn.trans (genericOn y).symm)

end MuThree.Application.FoamWordComparison
