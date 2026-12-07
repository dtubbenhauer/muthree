import Applications.FlagGeometricTail
import Applications.FlagActualCell
import Applications.FlagWholeLift
import Applications.FlagReducedWords
import Applications.FlagQuotientPresentation
import Applications.FlagLabelAction
import Applications.FlagSmoothStages

/-! The ordinary middle local map of §4F on the actual five-stage route
and the same Dynkin names as in §4D. The inputs are the sheaf operations,
the graded projective action and their coefficient changes. Neither branch,
the selected integral web summand, its ideal, nor a local matrix is assumed. -/
noncomputable section
namespace MuThree.Application.FlagLocalTheorem
open CategoryTheory Limits Opposite FlagRoute FlagTransfer FlagMultiplicity FlagOriginal
open FlagGeomBranches FlagIntegralGeometry FlagNormalizedBranch FlagRelativeShift
open FlagWholeLift FlagGeometricTail FlagActualCell SchubertLocal
open MuThree.BinaryGeometry.Pairing MuThree.MixedHom

variable {p D : ℕ} [Fact p.Prime] {I J : Type} [DecidableEq I] [DecidableEq J]
  {full : Stage (PermutationRank.Perm D)} (T : Route I D full)
  {a b : I} {x w : PermutationRank.Perm D} (S : Survives T a x) (V : Survives T b w)

/-- Uniform integral and ordinary linear structures on the actual stages
of the characteristic-p Dynkin→full-flag comparison. -/
class Scalars where
  [dynkinAdd : Preadditive T.dynkin.C]
  [openAdd : Preadditive T.opened.stage.C]
  [partialAdd : Preadditive T.flags.stage.C]
  [leftAdd : Preadditive T.left.stage.C]
  [rightAdd : Preadditive T.right.stage.C]
  [fullAdd : Preadditive full.C]
  [partialInt : Linear ℤ_[p] T.flags.stage.C]
  [leftInt : Linear ℤ_[p] T.left.stage.C]
  [rightInt : Linear ℤ_[p] T.right.stage.C]
  [fullInt : Linear ℤ_[p] full.C]
  [source : Linear ℚ_[p] T.dynkin.K]
  [opened : Linear ℚ_[p] T.opened.stage.K]
  [twoFlags : Linear ℚ_[p] T.flags.stage.K]
  [opBips : HasFiniteBiproducts T.dynkin.Kᵒᵖ]
  [openLin : T.restrict.generic.Linear ℚ_[p]]
  [frameLin : T.descend.generic.Linear ℚ_[p]]
  [frames : T.descend.integral.Full]
  [fixedLin : T.fixFlag.integral.Linear ℤ_[p]]
  [fixed : T.fixFlag.integral.Full]
attribute [instance] Scalars.dynkinAdd Scalars.openAdd Scalars.partialAdd Scalars.leftAdd Scalars.rightAdd
  Scalars.fullAdd Scalars.partialInt Scalars.leftInt Scalars.rightInt Scalars.fullInt Scalars.source
  Scalars.opened Scalars.twoFlags Scalars.opBips Scalars.openLin Scalars.frameLin Scalars.frames
  Scalars.fixedLin Scalars.fixed

variable [Scalars (p:=p) T] (B : Fibres D p full.C)
  {C G : Type} [Category.{0} C] [Preadditive C] [Linear ℤ_[p] C]
  [HasFiniteBiproducts C] [IsIdempotentComplete C] [Category.{0} G] [Preadditive G] [Linear ℚ_[p] G]
  [HasFiniteBiproducts G] (A : Characters J C G) [A.generic.Additive] (lo hi : J)

/-- Functors and cohomological identifications, independently meaningful
at any weight and surviving pair. Lower degree-zero scalar identifications
are just those for the constant sheaf on its smooth connected support and
for the corresponding matching. -/
structure Geometry {r : ℕ} (weight : FlagKwon.Rectangle r 3) (name : J↪I) where
  covers : FlagLabelAction.Model (FlagOpposite.characters T.dynkin.chars) A name
  presentation : FlagQuotientPresentation.Model ℤ_[p] covers.integral weight
  genericPresentation : FlagQuotientPresentation.Model ℚ_[p] covers.generic weight
  [linearQuotient : covers.generic.Linear ℚ_[p]]
  shifts : Shifts (K:=ℚ_[p]) (FlagLabelAction.action covers)
  schur (u : End ((FlagOpposite.characters T.dynkin.chars).IC a 0)) : ∃c : ℚ_[p],u=c • 𝟙 _
  scalar (Y : C) (c : ℤ_[p]) : A.generic.map (c • 𝟙 Y)=algebraMap ℤ_[p] ℚ_[p] c • 𝟙 _
  cell : Theory B x w full.chars
  stages : FlagSmoothStages.Stages T S V cell
  commonParity (i : PermutationRank.Perm D) : B.parity i ≅ full.chars.parity i
attribute [instance] Geometry.linearQuotient

/-- Both flag-bundle refinements, fixing a full flag, the open restriction
and the adjunction compute the matrix of the actual point cohomology map.
The graded unit is the chosen output of §4D.1 or §4D.2 and supplies both
equal shifts on the cyclotomic branch and rank one on the ordinary cell. -/
def matrix {r : ℕ} {weight : FlagKwon.Rectangle r 3} {name : J↪I} (M : Geometry T S V B A weight name)
    (lowerName : name lo=a) (upperName : name hi=b) (aligned : x=Layered.triples D)
    {F : IntegralPair} {i j n} (fullAt : FullAt F i j n) (pos : 0<n)
    (P : Decomposition J) (W : C) (Z : Decompositions (O:=ℤ_[p]) (K:=ℚ_[p]) A P lo F W)
    (matchingO : HZero ℤ_[p] (A.parity lo)) (matchingK : HZero ℚ_[p] (A.generic.obj (A.parity lo)))
    (idx : Fin Z.modular.N) (label : Z.modular.label idx=hi) (unit : P.coeff hi lo=one)
    (sourceDiagonal : coeff T.dynkin.chars a a 0=1)
    (sourceUnit : coeff T.dynkin.chars b a 0=1) : ParityMatrix B x w n := by
  let f:=algebraMap ℤ_[p] ℚ_[p]
  have inj : Function.Injective f := IsFractionRing.injective _ _
  have low (d) : coeff A lo lo d=one d := by
    unfold coeff
    rw [A.iso _ _ Z.lower,A.basis]
    change (if lo=lo ∧ (0:ℤ)=d then 1 else 0)=(Finsupp.single 0 1 : Laurent) d
    rw [Finsupp.single_apply];simp
  have high (d) : coeff A hi lo d=one d := by rw [←Z.character,unit]
  have found : P.coeff (Z.modular.label idx) lo=one := label ▸ unit
  let web:=Classical.choice (FlagIntegralAssembly.web fullAt pos A W lo f inj (M.scalar _) matchingO matchingK
    Z.integral Z.generic Z.lower Z.ordinary Z.matching Z.genericBasis Z.modular P Z.lift Z.character idx found)
  have webIdeal:=web_ideal web
  rw [label] at webIdeal
  letI : (FlagLabelAction.action M.covers).integral.Full := FlagQuotientPresentation.full _ _ weight M.presentation
  letI : (FlagLabelAction.action M.covers).generic.Linear ℚ_[p] := M.linearQuotient
  have two:=FlagTwoBranches.ideal T S V f inj A (FlagLabelAction.action M.covers) M.shifts (lowerName ▸ FlagLabelAction.survivor M.covers lo) (upperName ▸ FlagLabelAction.survivor M.covers hi) sourceDiagonal sourceUnit M.schur
    low high M.scalar matchingO matchingK (M.stages.partialFlags aligned)
  have occurrence : coeff full.chars w x 0=1 :=
    (transfer T _ _ _ _ S V 0).symm.trans sourceUnit
  have opened:=(restrict_preserves ((M.stages.openUnion aligned).edge occurrence)).trans
    ((full_ideal T S V (M.stages.refinements aligned)).trans (two.trans webIdeal))
  exact FlagActualCell.matrix M.cell (Nat.ne_of_gt pos) opened occurrence

end MuThree.Application.FlagLocalTheorem
