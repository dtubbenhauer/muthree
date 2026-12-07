import Applications.FlagLocalTheorem
import Applications.FlagHomogeneousLift
import Applications.FlagPrimitiveLift

/-! The unrestricted first assertion of §4F.1, with the upper orbit
selected from an arbitrary modular web decomposition rather than supplied
as a preferred upper. The proof works at any bad prime of a positive
rank-one integral pairing and uses the same summand throughout. -/
noncomputable section
namespace MuThree.Application.FlagGeneralMatrix
open CategoryTheory Limits FlagTransfer FlagRoute FlagMultiplicity FlagOriginal FlagMissingMatching
open FlagWholeLift FlagLocalTheorem SchubertLocal FlagKwon FlagArbitraryCut FlagIntegralAssembly
open MuThree.BinaryGeometry.Pairing MuThree.MixedHom MuThree.FlagLabels

variable {p D n r : ℕ} [Fact p.Prime] {I J : Type} [DecidableEq I] [DecidableEq J]
  (O : FlagArbitraryCut.Orbits I J r D) [Scalars (p:=p) O.atlas.route] (B : Fibres D p O.atlas.full.stage.C)
  {C G : Type} [Category.{0} C] [Preadditive C] [Linear ℤ_[p] C] [HasFiniteBiproducts C] [IsIdempotentComplete C]
  [Category.{0} G] [Preadditive G] [Linear ℚ_[p] G] [HasFiniteBiproducts G]
  (A : Characters I C G) [A.generic.Additive] (P : Decomposition I) (W : C) (x : I)
  {F : IntegralPair} (Z : Decompositions (O:=ℤ_[p]) (K:=ℚ_[p]) A P x F W)
  {i j} (full : FullAt F i j n) (pos : 0<n) (bad : p∣n)

include full pos bad in
theorem selected [Linear (ZMod p) Z.E] (R : Z.E) (change : FlagIntegralPairing.Change (ZMod p) F R Z.residue)
    (alive : 𝟙 R≠0) (labels : FlagMissingMatching.Labels Z.modular R x)
    (H : FlagGeomBranches.HZero ℚ_[p] (A.generic.obj (A.parity x))) :
    ∃a : Fin Z.modular.N,Z.modular.label a≠x ∧ Z.modular.shift a=0 ∧ P.coeff (Z.modular.label a) x=one := by
  have absent:=residue_absent p (field full change) full bad alive Z.modular x labels
  have nz : 𝟙 (A.generic.obj (A.parity x))≠0 := by
    intro z
    have eqn:=congrArg (fun f : End _=>Z.lower.inv≫f≫Z.lower.hom) z
    exact FlagNormalizedBranch.regularIC _ _ _ (by simpa using eqn)
  have whole:=FlagSelectedLift.whole_character A full pos W (A.parity x) (field full Z.generic) nz H.scalar
    Z.ordinary x Z.matching Z.genericBasis
  let family:=fun j : Fin Z.modular.N=>(Z.lift.shift (Z.modular.shift j)).obj (A.parity (Z.modular.label j))
  let iso:=A.generic.mapIso Z.lift.lifts ≪≫ A.generic.mapBiproduct family
  apply FlagHomogeneousLift.select P x Z.modular.label Z.modular.shift absent
  intro d
  have sum:=whole d
  rw [A.iso _ _ iso,A.sum] at sum
  convert sum using 1
  exact Finset.sum_congr rfl (fun a _=>(Z.lift.character (Z.modular.label a) x (Z.modular.shift a) d).symm)

include full pos bad in
theorem local_form [Linear (ZMod p) Z.E] (R : Z.E) (change : FlagIntegralPairing.Change (ZMod p) F R Z.residue)
    (alive : 𝟙 R≠0) (labels : FlagMissingMatching.Labels Z.modular R x)
    (H : FlagGeomBranches.HZero ℚ_[p] (A.generic.obj (A.parity x)))
    (intH0 : FlagGeomBranches.HZero ℤ_[p] (A.parity x))
    (T : GradedReciprocity p (O.table x) P O.atlas.source.stage O.dynkin)
    (M : ∀j : I, FlagLocalTheorem.Geometry O.atlas.route (O.survives x) (O.survives j) B A (O.table x) O.dynkin)
    (sch : Schensted) (signs : ℕ→Bool) (size : D=cutDimension r signs)
    (flow : (O.table x).cols=signedColumns r signs) (support : Support O.atlas.full.stage) :
    ∃a : Fin Z.modular.N,let b:=Z.modular.label a;let w:=(O.native b).w
      b≠x ∧ Z.modular.shift a=0 ∧ P.coeff b x=one ∧ PermutationRank.Strict (Layered.triples D) w ∧
      LongestDecreasingBound (FlagLongest.word w) 3 ∧ Nonempty (ParityMatrix B (Layered.triples D) w n) := by
  obtain ⟨a,diff,shift,row⟩:=selected A P W x Z full pos bad R change alive labels H
  let b:=Z.modular.label a
  have diagonal:=(T.transfer x x 0).symm.trans (P.diagonal x)
  have chosen : coeff O.atlas.source.stage.chars (O.dynkin b) (O.dynkin x) 0=1 := by
    rw [←T.transfer,row];exact Finsupp.single_eq_same
  have lo:=matching_permutation sch _ (O.native x) signs size flow
  have matrix:=FlagLocalTheorem.matrix O.atlas.route (O.survives x) (O.survives b) B A x b (M b) rfl rfl lo
    full pos P W Z intH0 H a rfl row diagonal chosen
  have hne : (O.native x).w≠(O.native b).w :=
    fun eqn=>diff (O.dynkin.injective (FlagRoute.injective (O.survives x) (O.survives b) eqn)).symm
  have positive : 0<coeff O.atlas.full.stage.chars (O.native b).w (O.native x).w 0 := by
    rw [←transfer O.atlas.route _ _ _ _ (O.survives x) (O.survives b)]
    change 0<coeff O.atlas.source.stage.chars (O.dynkin b) (O.dynkin x) 0
    omega
  exact ⟨a,diff,shift,row,lo ▸ strict _ support _ _ hne positive,(arrays _ _ sch).2,⟨lo ▸ matrix⟩⟩

include full pos bad in
/-- Read both generic and integral mixed Hom spaces, and the two matching
endomorphism coordinates, directly from the literal scalar-change tower
of the original arbitrary web. The residue Hom space is tensor change
of that same integral presentation at the bad prime. -/
theorem from_lattice {k : ℕ} {Ports : Type} (arcs : FlagMatchingScalars.Arcs k Ports)
    (L : FlagPrimitiveLift.Model (O:=ℤ_[p]) (K:=ℚ_[p]) A P x F W arcs)
    (groups : FlagEveryCut.MixedGroups)
    (genericHoms : FlagPrimitiveLift.Homogeneous ℚ_[p] groups (FlagPrimitiveLift.ordinaryModels A)
      (A.generic.obj (A.parity x)) (A.generic.obj W))
    [Linear (ZMod p) L.E] (R : L.E) (res : FlagIntegralPairing.Change (ZMod p) F R L.residue)
    (models : GradedModels I L.E) (reduce : C ⥤ L.E)
    (normalized : ∀a,reduce.obj (A.parity a) ≅ models.obj a 0)
    (matchIso : R ≅ reduce.obj (A.parity x))
    (named : ∀j,L.modular.object j ≅ models.obj (L.modular.label j) (L.modular.shift j))
    (degrees : FlagPrimitiveLift.Homogeneous (ZMod p) groups models R L.residue)
    (lattice : GradedReciprocity p (O.table x) P O.atlas.source.stage O.dynkin)
    (sheaves : ∀j : I,FlagLocalTheorem.Geometry O.atlas.route (O.survives x) (O.survives j) B A (O.table x) O.dynkin)
    (sch : Schensted) (signs : ℕ→Bool) (size : D=cutDimension r signs)
    (flow : (O.table x).cols=signedColumns r signs) (support : Support O.atlas.full.stage) :
    ∃a : Fin L.modular.N,let b:=L.modular.label a;let w:=(O.native b).w
      b≠x ∧ L.modular.shift a=0 ∧ P.coeff b x=one ∧ PermutationRank.Strict (Layered.triples D) w ∧
      LongestDecreasingBound (FlagLongest.word w) 3 ∧ Nonempty (ParityMatrix B (Layered.triples D) w n) := by
  let Z := L.splittings (genericHoms.labels L.ordinary x L.lower L.genericBasis)
  letI : Linear (ZMod p) Z.E := inferInstanceAs (Linear (ZMod p) L.E)
  let e:=matchIso ≪≫ normalized x
  have alive : 𝟙 R≠0:=by
    intro h
    have zero:=congrArg (fun f : End R=>e.inv ≫ f ≫ e.hom) h
    exact models.alive x 0 (by simpa using zero)
  let labels:=degrees.labels L.modular x e named
  exact local_form O B A P W x Z full pos bad R res alive labels L.genericH0 L.integralH0
    lattice sheaves sch signs size flow support

end MuThree.Application.FlagGeneralMatrix
