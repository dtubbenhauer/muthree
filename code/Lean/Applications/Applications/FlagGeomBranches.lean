import Applications.FlagFourF
import Applications.FlagSelectedWeb
import Applications.FlagOrbitRoute
import Applications.FlagRelativeShift

/-! Realizations of the two branches and the last two restrictions in
4F.1. Retaining a rank-one point stalk or a quotient-simple head detects
the same generic Dynkin summand. Degree-zero scalar endomorphisms of a
constant sheaf are read from H⁰ of its connected support. -/
noncomputable section
namespace MuThree.Application.FlagGeomBranches
open CategoryTheory Limits FlagIntegralGeometry FlagRetained FlagOrbitRoute FlagIdealRoute
variable {O K C : Type} [CommRing O] [Field K] [Category.{0} C] [Preadditive C] [Linear O C]

/-- For a lower constant object on its connected smooth support, the
usual Hom-to-cohomology adjunction in degree zero gives this coordinate.
It is also the matching endomorphism coordinate in the foam category. -/
structure HZero (O : Type) [CommRing O] {C : Type} [Category.{0} C] [Preadditive C] [Linear O C] (X : C) where
  evaluate : End X ≃ₗ[O] O
  id : evaluate (𝟙 X)=1

theorem HZero.scalar {X : C} (H : HZero O X) (a : End X) : ∃r : O,a=r • 𝟙 X := by
  refine ⟨H.evaluate a,H.evaluate.injective ?_⟩
  simp [H.id]

theorem HZero.faithful {X : C} (H : HZero O X) : Function.Injective (fun r : O=>r • 𝟙 X) := by
  intro a b eqn
  simpa [H.id] using congrArg H.evaluate eqn

theorem HZero.conjugate {X Y : C} (H : HZero O Y) (e : X≅Y) (a : End X) : ∃r : O,a=r • 𝟙 X := by
  obtain ⟨r,h⟩:=H.scalar (e.inv≫a≫e.hom)
  refine ⟨r,?_⟩
  have eqn:=congrArg (fun v : End Y=>e.hom≫v≫e.inv) h
  simpa only [Category.assoc,Iso.hom_inv_id_assoc,Iso.hom_inv_id,Category.comp_id,Linear.smul_comp,
    Category.id_comp,Linear.comp_smul] using eqn

/-- Same-parity criterion on the generic fibre: the actual open rank-one
stalk of an unshifted constituent is a split nonzero summand of the
corresponding stalk of the lifted parity object. -/
theorem same_parity {I A G P : Type} [DecidableEq I] [Category.{0} A] [Category.{0} G] [Preadditive G]
    [HasFiniteBiproducts G] [Category.{0} P] [Preadditive P] (S : FlagTransfer.Characters I A G)
    (color : I → ZMod 2) (stalk : I→G⥤P) (x w : I)
    (alive : 𝟙 ((stalk x).obj (S.IC x 0))≠0)
    (vanishing : ∀a b,color a≠color b → IsZero ((stalk a).obj (S.generic.obj (S.parity b))))
    (occurs : 0<FlagTransfer.coeff S w x 0) : color x=color w := by
  by_contra diff
  obtain ⟨i,p,retract⟩:=generic_retract S w x 0 occurs
  let F:=stalk x
  have zero:=vanishing x w diff
  have left : F.map i=0 := zero.eq_of_tgt _ _
  have ri : F.map i≫F.map p=𝟙 (F.obj (S.IC x 0)) := by rw [←F.map_comp,retract,F.map_id]
  exact alive (by rw [←ri,left,zero_comp])

/-- Uniform open Hom lifting for complexes of identical pariversity,
including the mixed directions. The closed-open triangle is the real Hom
sequence, and JMW's odd-Ext vanishing is used on its obstruction term. -/
structure Open {I A D : Type} [Category.{0} A] [Category.{0} D] [Preadditive D]
    (F : A⥤D) (P : I→A) (color : I→ZMod 2) where
  triangle (a b : I) : Triangle F (P a) (P b)
  odd (a b : I) (same : color a=color b) : Subsingleton (triangle a b).obstruction

theorem Open.mixed {I A D : Type} [Category.{0} A] [Category.{0} D] [Preadditive D] {F : A⥤D}
    {P : I→A} {color : I→ZMod 2} (T : Open F P color) (a b : I) (same : color a=color b) :
    Function.Surjective (F.map : (P a⟶P b)→_) ∧ Function.Surjective (F.map : (P b⟶P a)→_) :=
  ⟨(T.triangle a b).onto (T.odd a b same),(T.triangle b a).onto (T.odd b a same.symm)⟩

/-- The normalized functors on a common coefficient diagram. The integral
objects can agree by isomorphism. Field and integral scalar endomorphisms
are derived from the individual lower cohomology coordinates, and the
middle lifts are supplied by a full projective functor or an open triangle. -/
structure Square (s : O→+*K) (P : Source K) (A : Objects O) where
  G : Type
  [cat : Category.{0} G]
  [add : Preadditive G]
  [lin : Linear K G]
  integral : P.C⥤A.C
  change : A.C⥤G
  generic : P.Kc⥤G
  [genericLinear : generic.Linear K]
  naturality : integral ⋙ change ≅ P.base ⋙ generic
  scalar (T : A.C) (r : O) : change.map (r • 𝟙 T)=s r • 𝟙 _
  low : integral.obj P.X ≅ A.lower
  high : integral.obj P.W ≅ A.upper
attribute [instance] Square.cat Square.add Square.lin Square.genericLinear

def Square.branch {s : O→+*K} {P : Source K} {A : Objects O} (F : Square s P A)
    (integral : HZero O A.lower) (field : HZero K (F.change.obj A.lower))
    (alive : 𝟙 (F.generic.obj P.S)≠0)
    (lift : Function.Surjective (F.integral.map : (P.X⟶P.W)→_) ∧ Function.Surjective (F.integral.map : (P.W⟶P.X)→_)) :
    Branch s P A where
  G:=F.G; integral:=F.integral;change:=F.change;generic:=F.generic;naturality:=F.naturality
  scalars:=F.scalar;lower:=F.low;upper:=F.high;survives:=alive
  closed:=integral.conjugate F.low
  simple:=field.conjugate ((F.naturality.app P.X).symm ≪≫ F.change.mapIso F.low)
  out:=lift.1;back:=lift.2

/-- Scalar injectivity of the image lower is automatic from its degree-zero
cohomology coordinate. An actual equivalence (fixed full flag) or the
two opposite localization Hom sequences (open Y) now give the last edges. -/
def restriction {P Q : Objects O} (F : P.C⥤Q.C) [F.Linear O]
    (lower : F.obj P.lower ≅ Q.lower) (upper : F.obj P.upper ≅ Q.upper)
    (source : HZero O P.lower) (target : HZero O (F.obj P.lower))
    (h : Function.Surjective (F.map : (P.lower⟶P.upper)→_) ∧ Function.Surjective (F.map : (P.upper⟶P.lower)→_)) :
    Restrict P Q :=
  ⟨F,lower,upper,source.scalar,target.faithful,h.1,h.2⟩

end MuThree.Application.FlagGeomBranches
