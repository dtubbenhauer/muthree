import Applications.FlagOrderMultiplicity
import Mathlib.CategoryTheory.Whiskering
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-! Change of the category of graded projectives through the signed
equivalence of 4C.1. The Brauer matrix is that of the cyclotomic algebra,
and the values on all web objects are computed by the equivalence. -/
noncomputable section
namespace MuThree.Application.FlagBrauerEquivalence
open CategoryTheory Limits Idempotents FlagOrderMultiplicity
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts preservesBinaryBiproducts_of_preservesBinaryProducts

variable {I C A : Type} [DecidableEq I] [Category.{0} C] [Preadditive C] [HasFiniteBiproducts C]
    [Category.{0} A] [Preadditive A] [HasFiniteBiproducts A]
    (e : Karoubi C ≌ Karoubi A) [e.functor.Additive] [e.inverse.Additive]

theorem indecomp (X : Karoubi C) (h : Indecomposable X) : Indecomposable (e.functor.obj X) := by
  refine ⟨fun zero=>h.1 (IsZero.of_iso (e.inverse.map_isZero zero) (e.unitIso.app X)),?_⟩
  intro Y Z d
  have split: X≅e.inverse.obj Y ⊞ e.inverse.obj Z := e.unitIso.app X ≪≫ e.inverse.mapIso d ≪≫ e.inverse.mapBiprod _ _
  rcases h.2 _ _ split with y|z
  · exact Or.inl (IsZero.of_iso (e.functor.map_isZero y) (e.counitIso.app Y).symm)
  · exact Or.inr (IsZero.of_iso (e.functor.map_isZero z) (e.counitIso.app Z).symm)

def pull (P : Brauer I A) : Brauer I C where
  shifts s:=e.functor ⋙ P.shifts s ⋙ e.inverse
  projective i:=e.inverse.obj (P.projective i)
  coefficients:=P.coefficients
  char X:=P.char (e.functor.obj X)
  invariant V W s:=P.invariant _ _ ⟨e.functor.mapIso s.some⟩
  add V W x d:=by rw [P.invariant _ _ ⟨e.functor.mapBiprod V W⟩,P.add]
  normalized b x d:=(congrFun (congrFun (P.invariant _ _ ⟨e.counitIso.app (P.projective b)⟩) x) d).trans (P.normalized b x d)
  graded s b x d:=by
    let Q:=P.projective b
    let tr:=P.shifts s
    let u:= e.counitIso.app (tr.obj (e.functor.obj (e.inverse.obj Q))) ≪≫ tr.mapIso (e.counitIso.app Q)
    change P.char (e.functor.obj (e.inverse.obj _)) x d=_
    exact (congrFun (congrFun (P.invariant _ _ ⟨u⟩) x) d).trans (P.graded _ _ _ _)
  classification V h:=by
    obtain ⟨b,t,⟨u⟩⟩:=P.classification _ (indecomp e V h)
    let v:=u ≪≫ (P.shifts t).mapIso (e.counitIso.app (P.projective b)).symm
    exact ⟨b,t,⟨e.unitIso.app V ≪≫ e.inverse.mapIso v⟩⟩

def shiftZero (P : Brauer I A) (hz : P.shifts 0 ≅ 𝟭 (Karoubi A)) :
    (pull e P).shifts 0 ≅ 𝟭 (Karoubi C) :=
  Functor.isoWhiskerLeft e.functor (Functor.isoWhiskerRight hz e.inverse) ≪≫
    Functor.isoWhiskerLeft e.functor (Functor.leftUnitor e.inverse) ≪≫ e.unitIso.symm

end MuThree.Application.FlagBrauerEquivalence
