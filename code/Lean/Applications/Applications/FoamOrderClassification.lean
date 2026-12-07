import Applications.OrderSplitting
import Applications.UniversalProduct

/-! Full order and field-object statements with the sign of the actual
projection retained. Scalar extension takes *every* pair of ordinary
mixed morphisms to their scalar and through composites in the field
category, so the normalized matching maps are constructed in the proof. -/
noncomputable section
namespace MuThree.Application.FoamOrderClassification
open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents
open MuThree.MixedHom MuThree.BinaryGeometry.IntegerPairings Orders OrderCategory
open scoped TensorProduct
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {A : Type} [Ring A] {n : ℕ} {m : ℤ} {y : A}

structure Integral (n : ℕ) (m : ℤ) (y : A) where
  z : A
  normalized : (z=y ∧ m=(n:ℤ)) ∨ (z= -y ∧ m= -(n:ℤ))
  sq : z*z=(n:ℤ) • z
  standard : Standard z
  polynomial : A ≃+* AdjoinRoot (relation n)
  generator : polynomial z=AdjoinRoot.root _

theorem classify (b : _root_.Basis (Fin 2) ℤ A) (hn : 2≤n) (measured : m.natAbs=n)
    (raw : y*y=m • y) (prim : Primitive y) : Nonempty (Integral n m y) := by
  have hm : m=(n:ℤ) ∨ m= -(n:ℤ) := by omega
  obtain ⟨z,mark,sq,pr⟩ : ∃ z:A, ((z=y ∧ m=(n:ℤ)) ∨ (z= -y ∧ m= -(n:ℤ))) ∧ z*z=(n:ℤ) • z ∧ Primitive z := by
    rcases hm with pos|neg
    · exact ⟨y,Or.inl ⟨rfl,pos⟩,raw.trans (congrArg (· • y) pos),prim⟩
    · refine ⟨-y,Or.inr ⟨rfl,neg⟩,?_,?_⟩
      · rw [neg_mul_neg,raw,neg,neg_smul,smul_neg]
      · intro k v eq;apply prim k (-v);rw [smul_neg,←eq,neg_neg]
  obtain ⟨B⟩:=standard_basis b z _ (by omega : (2:ℤ)≤n) sq pr
  obtain ⟨E,root⟩:=quotient_order b z _ (by omega : (2:ℤ)≤n) sq pr
  exact ⟨z,mark,sq,B,E,root⟩

universe v u
variable {K : Type} [Field K] {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C] [Linear K C]

/-- The maps of degree-zero integral Homs into the field foam category
and their two scalar-extension composition laws, stated for arbitrary
mixed morphisms in either direction. -/
structure Fiber {P : Presentation} (H : ReflectedPair P) (through : State P→State H.opposite→A) (X R : C) where
  change : Change (A:=A) (K:=K) X
  up : State P→(R⟶X)
  down : State H.opposite→(X⟶R)
  matching (i p) : up i≫down p=(H.compose p i:K) • 𝟙 R
  web (i p) : down p≫up i=change.ringEquiv ((1:K)⊗ₜ[ℤ](through i p))

structure SplitResult (X R : C) : Prop where
  splitting : ∃ P : Karoubi C, Nonempty ((toKaroubi C).obj R ≅ P) ∧
    Indecomposable P ∧ Indecomposable P.complement ∧ ¬Nonempty (P ≅ P.complement) ∧
    Nonempty ((toKaroubi C).obj X ≅ P ⊞ P.complement)

/-- Indecomposability in dividing characteristic and the actual matching
as the first indecomposable factor in every other characteristic. -/
theorem residue {P : Presentation} (H : ReflectedPair P) {X R : C} (through : State P→State H.opposite→A)
    (i : State P) (p : State H.opposite) (D : Integral n (H.compose p i) (through i p))
    (B : Fiber (K:=K) H through X R) (ℓ : ℕ) [CharP K ℓ] :
    (ℓ∣n → Indecomposable ((toKaroubi C).obj X)) ∧ (¬ℓ∣n → SplitResult X R) := by
  refine ⟨dividing D.standard n D.sq X B.change ℓ,?_⟩
  intro survives
  have nz : (n:K)≠0 := fun eq=>survives ((CharP.cast_eq_zero_iff K ℓ n).mp eq)
  rcases D.normalized with ⟨pos,val⟩|⟨neg,val⟩
  · refine ⟨surviving D.standard n D.sq B.change nz (B.up i) (B.down p) ?_ ?_⟩
    · rw [B.matching,val,Int.cast_natCast]
    · rw [B.web,pos]
  · refine ⟨surviving D.standard n D.sq B.change nz (B.up i) (-B.down p) ?_ ?_⟩
    · rw [Preadditive.comp_neg,B.matching,val,Int.cast_neg,Int.cast_natCast,neg_smul,neg_neg]
    · rw [Preadditive.neg_comp,B.web,neg,TensorProduct.tmul_neg,map_neg]

end MuThree.Application.FoamOrderClassification
