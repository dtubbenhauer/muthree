import Applications.FlagPointSections

/-! The matrix from the closed-cell adjunction is exactly the natural
costalk-to-stalk map on ordinary degree −ℓ(x) cohomology at a point.
The final Schubert matrix is computed from the local-map blocks. -/
noncomputable section
namespace MuThree.Application.FlagOpenMatrix
open CategoryTheory Limits FlagGeomBranches FlagClosedAdjunction FlagPointSections FlagIntegralGeometry
open SchubertLocal

variable {p D : ℕ} [Fact p.Prime] {C H V : Type} [Category.{0} C] [Category.{0} H] [Category.{0} V]
  [Preadditive C] [Preadditive H] [Linear ℤ_[p] C] [Linear ℤ_[p] H] [HasFiniteBiproducts C]
  (B : Fibres D p V) (x w : Equiv.Perm (Fin D))

/-- The point computations coincide with restriction of the actual local
natural transformation from the full flag to the open Y. These comparison
isomorphisms are natural in the original sheaf. No basis is involved. -/
structure Restriction (F : C⥤ModuleCat.{0} ℤ_[p]) {A E : C} (δ : A⟶E) where
  costalk : F.obj A ≃ₗ[ℤ_[p]] (B.costalk x (middle x)).obj (B.parity w)
  stalk : F.obj E ≃ₗ[ℤ_[p]] (B.stalk x (middle x)).obj (B.parity w)
  natural (z : F.obj A) : stalk ((F.map δ).hom z)=((B.naturalMap x (middle x)).app (B.parity w)).hom (costalk z)

def middleCoordinates {S : ℤ→C} {A E : C} (F : C⥤ModuleCat.{0} ℤ_[p]) [F.Additive] [F.Linear ℤ_[p]]
    (T : Point F S) (δ : A⟶E) (P : Pieces S A E) (Z : HZero ℤ_[p] (S 0)) (Q : Restriction B x w F δ) :
    Middle p B x w where
  rows:=P.rows
  cols:=P.cols
  M:=middleMatrix P δ Z
  source:=(coordinate F T P.input P.inNotZero P.src).symm.trans Q.costalk
  target:=(coordinate F T P.output P.outNotZero P.dst).symm.trans Q.stalk
  actual f:=by
    let cin:=coordinate F T P.input P.inNotZero P.src
    let cout:=coordinate F T P.output P.outNotZero P.dst
    have eqn:=matrix F T P δ Z f
    have back:=congrArg cout.symm eqn
    change cout.symm (cout ((F.map δ).hom (cin.symm f)))=cout.symm ((middleMatrix P δ Z).mulVec f) at back
    rw [LinearEquiv.symm_apply_apply] at back
    exact (congrArg Q.stalk back.symm).trans (Q.natural (cin.symm f))

end MuThree.Application.FlagOpenMatrix
