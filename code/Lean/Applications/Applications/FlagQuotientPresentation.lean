import Applications.FlagProjectiveFull
import Applications.FlagQuotientHead

/-! The functor out of dual Dynkin parity sheaves that is used in the
two-branch integral comparison is presented by the *ordinary-to-cyclotomic*
KLR quotient on graded projectives, between the two usual equivalences.
Fullness is derived from the literal integral quotient. -/
noncomputable section
namespace MuThree.Application.FlagQuotientPresentation
open CategoryTheory GradedWords FlagScalar FlagOriginal FlagKwon FlagProjectiveFull
open scoped TensorProduct

variable {C D : Type} [Category.{0} C] [Category.{0} D] (O : Type) [CommRing O] (F : C⥤D)

variable {r : ℕ} (weight : Rectangle r 3)

structure Model where
  dynkin : Grading (O ⊗[ℤ] FlagInflation.Dynkin (2*r-1) (strands weight) (CyclotomicFoams.toSink r) (beta weight))
  cyclotomic : Grading (O ⊗[ℤ] FoamWordComparison.Source (2*r-1) (strands weight)
    (CyclotomicFoams.toSink r) (beta weight) (CyclotomicFoams.coefficient r))
  homogeneous : preserves dynkin cyclotomic (quotientAt weight O)
  leftGrading : Direct dynkin
  rightGrading : Direct cyclotomic
  ordinary : C ≌ Projective dynkin
  signedWeb : Projective cyclotomic ≌ D
  action : (ordinary.functor ⋙ change (quotientAt weight O) homogeneous) ⋙ signedWeb.functor ≅ F

theorem full (P : Model O F weight) : F.Full := by
  letI : (change (quotientAt weight O) P.homogeneous).Full :=
    full_klr weight O P.dynkin P.cyclotomic P.homogeneous P.leftGrading P.rightGrading
  exact Functor.Full.of_iso P.action

end MuThree.Application.FlagQuotientPresentation
