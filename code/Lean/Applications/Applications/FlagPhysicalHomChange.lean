import Applications.FlagIntegralAssembly
import Applications.FlagMatchingScalars
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Coefficient change of the same literal integral matching, web and
foam composition, first to a valuation ring and then its fraction field.
The comparison maps apply to every object and every Hom. -/
noncomputable section
namespace MuThree.Application.FlagPhysicalHomChange
open CategoryTheory Limits FlagIntegralPairing FlagIntegralAssembly FlagGeomBranches FlagIntegralGeometry
open FlagTransfer FlagMissingMatching FlagMultiplicity FlagSelectedLift FlagMatchingScalars
open MuThree.MixedHom MuThree.BinaryGeometry.Pairing
open scoped TensorProduct
variable {Z C : Type} [Category.{0} Z] [Preadditive Z] [Category.{0} C] [Preadditive C]

/-- Identification of the two integral universal-construction quotients
with the two integral foam Hom groups, retaining the value of stacking
each pair of integral states. -/
structure Raw (F : IntegralPair) (R W : Z) where
  up : lattice F.inclusion ≃ₗ[ℤ] (R ⟶ W)
  down : lattice F.projection ≃ₗ[ℤ] (W ⟶ R)
  stack (j i) : up (vector _ i) ≫ down (vector _ j)=F.scalar j i • 𝟙 R

/-- The ordinary scalar-extension theorem on homogeneous free Hom
lattices for all pairs of integrally drawn webs. The pure tensors
are the images of the same diagrams under the coefficient functor. -/
structure Extend (O : Type) [CommRing O] [Linear O C] (H : Z ⥤ C) where
  hom (X Y : Z) : O ⊗[ℤ] (X ⟶ Y) ≃ₗ[O] (H.obj X ⟶ H.obj Y)
  pure {X Y : Z} (f : X ⟶ Y) : hom X Y (1 ⊗ₜ[ℤ] f)=H.map f

variable {F : IntegralPair} {R W : Z} (B : Raw F R W) {O : Type} [CommRing O] [Linear O C]
  (H : Z ⥤ C) [H.Additive] (X : Extend O H)

private def transfer {P : Presentation} {I J : Z} {i j : C} (e : lattice P ≃ₗ[ℤ] (I ⟶ J))
    (r : H.obj I ≅ i) (w : H.obj J ≅ j) : O ⊗[ℤ] lattice P ≃ₗ[O] (i⟶j) :=
  ((LinearEquiv.baseChange ℤ O _ _ e).trans (X.hom I J)).trans (Linear.homCongr O r w)

private theorem transfer_pure {P : Presentation} {I J : Z} {i j : C} (e : lattice P ≃ₗ[ℤ] (I ⟶ J))
    (r : H.obj I ≅ i) (w : H.obj J ≅ j) (t : State P) :
    transfer H X e r w (1 ⊗ₜ[ℤ] vector P t)=r.inv ≫ H.map (e (vector _ t)) ≫ w.hom := by
  change Linear.homCongr O r w (X.hom I J (1 ⊗ₜ[ℤ] e (vector P t)))=_
  rw [X.pure,Linear.homCongr_apply,Category.assoc]

/-- The integral and generic `Change` objects in 4F.1 are obtained
by specializing this single construction twice. Neither requires an
assumption on their local scalar, divisibility or rank. -/
def change {r w : C} (mr : H.obj R≅r) (mw : H.obj W≅w) : Change O F r w where
  inclusion:=transfer H X B.up mr mw
  projection:=transfer H X B.down mw mr
  compose j i:=by
    simp only [transfer_pure,Category.assoc,Iso.hom_inv_id_assoc]
    rw [←Category.assoc (H.map _),←H.map_comp,B.stack,H.map_zsmul,H.map_id]
    simp [Int.cast_smul_eq_zsmul]

/-- Integral turning of this actual matching double followed by arbitrary
commutative scalar extension, including a complete discrete valuation
ring. The algebra map, rather than a chosen basis element, identifies the
identity cylinder. -/
def matching {k : ℕ} {P : Type} {A : Arcs k P} {L : CircleLaw} {r : C} (iso : H.obj R≅r)
    (B : UniversalProduct.GradedEnd (End R) (rank L A)) : HZero O r := by
  let b:Basis (Fin 1) ℤ (End R):=(UniversalProduct.degreeBasis B).reindex (finCongr (graded_rank L A).1)
  let b':Basis (Fin 1) O (End r):=((b.baseChange O).map (X.hom R R)).map (Linear.homCongr O iso iso)
  let e:End r ≃ₗ[O] O:=b'.equivFun.trans (LinearEquiv.funUnique (Fin 1) O O)
  let map : O ≃ₐ[O] End r:=AlgEquiv.ofBijective (Algebra.ofId O (End r)) (bijective_algebraMap_of_linearEquiv e.symm)
  exact ⟨map.symm.toLinearEquiv,map.symm.map_one⟩

variable {K V : Type} [Field K] [Algebra O K] [Category.{0} V] [Preadditive V] [Linear K V]

/-- Uniform scalar change from the valuation ring to the generic field. -/
structure Along (O K : Type) [CommRing O] [Field K] [Algebra O K] [Linear O C] [Linear K V]
    (J : C ⥤ V) where
  hom (X Y : C) : K ⊗[O] (X⟶Y) ≃ₗ[K] (J.obj X ⟶ J.obj Y)
  pure {X Y : C} (f : X⟶Y) : hom X Y (1 ⊗ₜ[O] f)=J.map f

/-- The single functorial coefficient tower. Tensor associativity identifies
the two-step generic extension with direct extension from the integers. -/
def tower (J : C ⥤ V) (Y : Along O K J) : Extend K (H ⋙ J) where
  hom I T:=((TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ O K K (I ⟶ T)).symm.trans
    (LinearEquiv.baseChange O K _ _ (X.hom I T))).trans (Y.hom _ _)
  pure {I T} f:=by
    simp only [LinearEquiv.trans_apply,TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,LinearEquiv.baseChange]
    change Y.hom _ _ (1 ⊗ₜ[O] X.hom I T (1 ⊗ₜ[ℤ] f))=_
    rw [X.pure,Y.pure]
    rfl

/-- Both required mixed Hom comparisons and the two identity-normalized
degree-zero rings on the same ordinary and generic matching. -/
structure Both (O K : Type) [CommRing O] [Field K] [Linear O C] [Linear K V] (F : IntegralPair)
    (r w : C) (J : C ⥤ V) where
  integral : Change O F r w
  generic : Change K F (J.obj r) (J.obj w)
  h0 : HZero O r
  hk : HZero K (J.obj r)

def both {r w : C} (mr : H.obj R≅r) (mw : H.obj W≅w) (J : C ⥤ V) [J.Additive] (Y : Along O K J)
    {k : ℕ} {P : Type} {A : Arcs k P} {L : CircleLaw} (T : UniversalProduct.GradedEnd (End R) (rank L A)) :
    Both O K F r w J :=
  ⟨change B H X mr mw,change B (H ⋙ J) (tower H X J Y) (J.mapIso mr) (J.mapIso mw),
    matching H X mr T,matching (H ⋙ J) (tower H X J Y) (J.mapIso mr) T⟩

/-- Integral foam presentation of the same two diagrams over a splitting
coefficient tower. The datum is prior to any computation of either
mixed Hom ideal or the degree-zero scalar rings. -/
structure Coefficients (O K : Type) [CommRing O] [Field K] [Algebra O K] [Linear O C] [Linear K V]
    (F : IntegralPair) (r w : C) (J : C ⥤ V) {k : ℕ} {P : Type} (A : Arcs k P) where
  Z : Type
  [cat : Category.{0} Z]
  [add : Preadditive Z]
  matching : Z
  web : Z
  raw : Raw F matching web
  integral : Z ⥤ C
  [additive : integral.Additive]
  hom : Extend O integral
  rational : Along O K J
  matchIso : integral.obj matching≅r
  webIso : integral.obj web≅w
  circle : CircleLaw
  turned : UniversalProduct.GradedEnd (End matching) (rank circle A)
attribute [instance] Coefficients.cat Coefficients.add Coefficients.additive

def Coefficients.comparison {r w : C} {J : C ⥤ V} [J.Additive] {k : ℕ} {P : Type} {A : Arcs k P}
    (D : Coefficients O K F r w J A) : Both O K F r w J :=
  both D.raw D.integral D.hom D.matchIso D.webIso J D.rational D.turned

end MuThree.Application.FlagPhysicalHomChange
