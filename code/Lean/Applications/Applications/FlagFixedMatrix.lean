import Applications.FlagLocalTheorem
import Applications.ManuscriptFlags
import Applications.FlagPrimitiveLift

/-! The same two canonical-flow labels, before choosing the prime, are
used in the ordinary middle intersection form. On a bad fibre the
two-term rational character determines the unique possible upper name.
The selected index in an arbitrary integral decomposition is produced
from these characters, rather than postulated. -/
noncomputable section
namespace MuThree.Application.FlagFixedMatrix
open CategoryTheory Limits Idempotents FlagTransfer FlagRoute FlagMultiplicity FlagOriginal
open FlagWholeLift FlagLocalTheorem SchubertLocal FlagOrderMultiplicity
open MuThree.BinaryGeometry.Pairing MuThree.MixedHom

variable {p D n r : ℕ} [Fact p.Prime] {I : Type} [DecidableEq I] {H : James.Coordinates D}
  {X : Fixed r D} {V : OrdinaryWeb I n} {F : Coordinates D p H} (Q : AtPrime X V F)
  (B : Fibres D p F.full.C) (physical : IntegralPair) {k : ℕ} {Ports : Type} (arcs : FlagMatchingScalars.Arcs k Ports)

/-- Sheaf and lattice realizations for the integral web and its ordinary
coefficient extension. The lattice and rational objects carry every
degree of the whole web; neither a numerical multiplicity at one pair
nor a Smith invariant is an input. -/
structure Model where
  [scalars : Scalars (p:=p) Q.route]
  C : Type
  G : Type
  [cat : Category.{0} C]
  [add : Preadditive C]
  [lin : Linear ℤ_[p] C]
  [bip : HasFiniteBiproducts C]
  [complete : IsIdempotentComplete C]
  [genericCat : Category.{0} G]
  [genericAdd : Preadditive G]
  [genericLin : Linear ℚ_[p] G]
  [genericBip : HasFiniteBiproducts G]
  chars : Characters I C G
  [baseAdd : chars.generic.Additive]
  W : C
  lifts : FlagPrimitiveLift.Model (O:=ℤ_[p]) (K:=ℚ_[p]) chars Q.web.brauer.coefficients V.lower physical W arcs
  /-- Ordinary scalar extension from the rational split category to the
  generic fibre preserves graded characters on all objects. -/
  rationalExtension : Karoubi V.C ⥤ G
  ordinaryCharacter (Y : Karoubi V.C) (i d) :
    chars.count (rationalExtension.obj Y) i d=V.ordinary.char Y i d
  /-- The two scalar extensions evaluate the same integral web. -/
  webBaseChange : chars.generic.obj W ≅ rationalExtension.obj ((toKaroubi V.C).obj V.W)
  geometry : FlagLocalTheorem.Geometry Q.route Q.lower Q.upper B chars X.lowerTable ⟨Q.dynkinLabel,Q.injective⟩
attribute [instance] Model.scalars Model.cat Model.add Model.lin Model.bip Model.complete Model.genericCat
  Model.genericAdd Model.genericLin Model.genericBip Model.baseAdd

theorem Model.extend (M : Model Q B physical arcs) (i d) :
    M.chars.count (M.chars.generic.obj M.W) i d=V.ordinary.char ((toKaroubi V.C).obj V.W) i d := by
  rw [M.chars.iso _ _ M.webBaseChange]
  exact M.ordinaryCharacter _ i d

def matrix {physical : IntegralPair} {i j} (M : Model Q B physical arcs) (actual : FullAt physical i j n)
    (pos : 0<n) (divides : p∣n) (aligned : X.lower.w=Layered.triples D) : ParityMatrix B X.lower.w X.upper.w n := by
  letI : Scalars (p:=p) Q.route := M.scalars
  let P:=Q.web.brauer.coefficients
  have two:=generic_web V.saturated n (Nat.cast_ne_zero.mpr (Nat.ne_of_gt pos)) V.square
    V.matched V.ordinary V.lower V.upper V.different V.flowLower V.flowUpper
  have count (a d) : M.chars.count (M.chars.generic.obj M.W) a d=atom V.lower a d+atom V.upper a d :=
    (Model.extend Q B physical arcs M a d).trans (two.2 a d)
  let Z := M.lifts.splittings (M.lifts.labelsOfUnshiftedCharacter (fun a d nonzero => by
    rw [count]
    simp [atom, nonzero]))
  have picked:=FlagFixedLift.selected M.chars M.W P Z.modular Z.lift V.lower V.upper
    V.different count Z.lower Z.character
  let idx:=Classical.choose picked
  have label : Z.modular.label idx=V.upper := (Classical.choose_spec picked).1
  have unit : P.coeff V.upper V.lower=one := (residue_indicator V Q.web (Nat.ne_of_gt pos)).trans (if_pos divides)
  have diag := (Q.lattice.transfer V.lower V.lower 0).symm.trans (P.diagonal _)
  have occurrence : coeff Q.route.dynkin.chars (Q.dynkinLabel V.upper) (Q.dynkinLabel V.lower) 0=1 := by
    rw [←Q.lattice.transfer,unit];exact Finsupp.single_eq_same
  exact FlagLocalTheorem.matrix Q.route Q.lower Q.upper B M.chars V.lower V.upper M.geometry rfl rfl aligned
    actual pos P M.W Z M.lifts.integralH0 M.lifts.genericH0 idx label unit diag occurrence

end MuThree.Application.FlagFixedMatrix
