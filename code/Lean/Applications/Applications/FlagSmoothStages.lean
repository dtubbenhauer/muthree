import Applications.FlagSmoothCohomology
import Applications.FlagActualCell

/-! The flag side of the local form, instantiated on the actual surviving
labels. Smooth scalar rings and negative self-Hom vanishing of the
aligned lower orbit are computed from its rank locus. -/
noncomputable section
namespace MuThree.Application.FlagSmoothStages
open CategoryTheory Limits FlagRoute FlagTransfer FlagIntegralGeometry FlagGeomBranches
open FlagNormalizedBranch FlagGeometricTail FlagActualCell FlagSmoothCohomology SchubertLocal
open PermutationRank

/-- The localization triangle and ordinary parity stalks at all labels of
an equivariant stratification. The unshifted generic IC is nonzero on its
own dense orbit; the obstruction to restriction is the usual odd Ext. -/
structure Localization {I : Type} [DecidableEq I] (A : Stage I)
    {Y : Type} [Category.{0} Y] [Preadditive Y] (f : A.C ⥤ Y) where
  point : Type
  [cat : Category.{0} point]
  [add : Preadditive point]
  degree : I→ℤ
  stalk : I→ℤ→A.K⥤point
  dense (a) : 𝟙 ((stalk a (degree a)).obj (A.chars.IC a 0))≠0
  odd (i j) (q : ℤ) (h : (q : ZMod 2)≠(degree j : ZMod 2)) :
    IsZero ((stalk i q).obj (A.chars.generic.obj (A.chars.parity j)))
  boundary : Open f A.chars.parity (fun i=>(degree i : ZMod 2))
attribute [instance] Localization.cat Localization.add

variable {p D : ℕ} [Fact p.Prime] {I : Type} [DecidableEq I] {full : Stage (Perm D)}
  (T : Route I D full) {a b : I} {x w : Perm D} (S : Survives T a x) (V : Survives T b w)
  [Preadditive T.opened.stage.C] [Preadditive T.flags.stage.C] [Preadditive T.left.stage.C]
  [Preadditive T.right.stage.C] [Preadditive full.C]
  [Linear ℤ_[p] T.flags.stage.C] [Linear ℤ_[p] T.left.stage.C] [Linear ℤ_[p] T.right.stage.C] [Linear ℤ_[p] full.C]
  [Linear ℚ_[p] T.flags.stage.K]
  {B : Fibres D p full.C} (m : Theory B x w full.chars)

/-- Deleting the boundary of a Schubert variety. Positions are measured
relative to the fixed initial flag. -/
def punctured {P : Type} (position : P → Perm D) (x : Perm D) : Set P :=
  ({z | Bruhat (position z) x} \ {z | position z=x})ᶜ

def includeCell {P : Type} (position : P → Perm D) (x : Perm D) :
    {z // position z=x} → {z // z∈punctured position x} :=
  fun z=>⟨z.val,fun bad=>bad.2 z.prop⟩

/-- Restriction of a shifted closed constant along the fixed-first-flag
slice and an open immersion, and pushforward of constants on a closed
cell inclusion. The laws apply to arbitrary supports and every shift.
The first flag contributes a constant dimension to the normalization. -/
structure Excision
    (Q : Realization ℤ_[p] T.right.stage.C T.right.stage.chars.parity T.fixFlag.label)
    (F : full.C ⥤ m.opened) where
  P : Type
  position : P → Perm D
  fixed : P → Q.P
  slice (i : T.right.I) (z : P) : fixed z ∈ Q.base.support i ↔ Bruhat (position z) (Q.base.longest i)
  firstDim : ℤ
  normalized (i : T.right.I) : Q.objects.shift i=firstDim+(inversions (Q.base.longest i) : ℤ)
  openConstant : Set {z : P // z∈punctured position x} → ℤ → m.opened
  cellConstant : Set {z : P // position z=x} → ℤ → m.cell
  pull (Y : Set Q.P) (s : ℤ) (closed : Q.base.target.closed Y) :
    F.obj (T.fixFlag.integral.obj (Q.constants.sheaf Y s)) ≅
    openConstant {z | fixed z.val ∈ Y} (s-firstDim)
  pushforward (Y : Set {z : P // position z=x}) (s : ℤ) :
    m.push.obj (cellConstant Y s) ≅ openConstant (includeCell position x '' Y) s
  shifts (t : ℤ) : m.constant t ≅ cellConstant Set.univ ((inversions x : ℤ)+t)

def Excision.closedLower
    {Q : Realization ℤ_[p] T.right.stage.C T.right.stage.chars.parity T.fixFlag.label}
    {F : full.C ⥤ m.opened} (E : Excision T m Q F) (aligned : x=Layered.triples D) :
    F.obj (full.chars.parity x) ≅ m.push.obj (m.constant 0) := by
  let i := S.onRight
  have h : Q.base.longest i=x := Option.some.inj ((Q.names i).symm.trans S.fixFlag)
  have smooth := Q.base.lower i (h.trans aligned)
  have e := Q.objects.smooth i smooth.2.1
  have support : {z : {z : E.P // z∈punctured E.position x} | E.fixed z.val∈Q.base.support i} =
      includeCell E.position x '' Set.univ := by
    ext z
    constructor
    · intro hz
      have le : Bruhat (E.position z.val) x := by simpa only [h] using (E.slice i z.val).mp hz
      have atCell : E.position z.val=x := by
        by_contra ne
        exact z.prop ⟨le,ne⟩
      exact ⟨⟨z.val,atCell⟩,Set.mem_univ _,Subtype.ext rfl⟩
    · rintro ⟨u,-,rfl⟩
      apply (E.slice i u.val).mpr
      rw [h,u.prop]
      exact fun _ _=>le_rfl
  have degree : Q.objects.shift i-E.firstDim=(inversions x : ℤ)+0 := by
    rw [E.normalized,h];ring
  exact F.mapIso (T.fixFlag.keep _ _ S.fixFlag).some.symm ≪≫
    F.mapIso (T.fixFlag.integral.mapIso e) ≪≫ E.pull _ _ smooth.1 ≪≫
    eqToIso (congrArg₂ E.openConstant support degree) ≪≫
    (E.pushforward Set.univ _).symm ≪≫ (m.push.mapIso (E.shifts 0)).symm

structure Stages where
  partialIntegral : Realization ℤ_[p] T.flags.stage.C T.flags.stage.chars.parity (partialName T)
  partialGeneric : Realization ℚ_[p] T.flags.stage.K (fun j=>T.flags.stage.chars.generic.obj (T.flags.stage.chars.parity j)) (partialName T)
  double : Realization ℤ_[p] T.right.stage.C T.right.stage.chars.parity T.fixFlag.label
  [fixEquivalent : T.fixFlag.integral.IsEquivalence]
  [fixAdd : T.fixFlag.integral.Additive]
  [fixLinear : T.fixFlag.integral.Linear ℤ_[p]]
  scalar (Y : T.flags.stage.C) (r : ℤ_[p]) :
    T.flags.stage.chars.generic.map (r • 𝟙 Y)=algebraMap ℤ_[p] ℚ_[p] r • 𝟙 _
  dynkin : Localization T.dynkin T.restrict.integral
  both : FlagGeometricTail.Total (pair (O:=ℤ_[p]) T.flags.stage.chars S.onFlags V.onFlags)
  left : FlagGeometricTail.Total (pair (O:=ℤ_[p]) T.left.stage.chars S.onLeft V.onLeft)
  right : FlagGeometricTail.Total (pair (O:=ℤ_[p]) T.right.stage.chars S.onRight V.onRight)
  first : Bundle both left T.refineLeft.integral
  second : Bundle left right T.refineRight.integral
  cohomology : FlagSmoothCohomology.Total partialIntegral.constants both.zero.embed both.G
  restrict : full.C ⥤ m.opened
  [linear : restrict.Linear ℤ_[p]]
  excision : Excision T m double restrict
  upper : restrict.obj (full.chars.parity w) ≅ m.upper
  opened : Localization full restrict
attribute [instance] Stages.linear

variable {T S V m} (Z : Stages T S V m) (aligned : x=Layered.triples D)

def Stages.partialFlags : FlagTwoBranches.Partial T (algebraMap ℤ_[p] ℚ_[p]) a S.onFlags :=
  let matchName:partialName T S.onFlags=some (Layered.triples D):=(partial_label S).trans (congrArg some aligned)
  ⟨Z.scalar,Z.partialIntegral.h0 S.onFlags matchName,Z.partialGeneric.h0 S.onFlags matchName,
    Z.dynkin.point,Z.dynkin.degree,Z.dynkin.stalk,Z.dynkin.dense a,Z.dynkin.odd,Z.dynkin.boundary⟩

private def alongFunctor {C D : Type} [Category.{0} C] [Category.{0} D] [Preadditive C] [Preadditive D]
    {O : Type} [CommRing O] [Linear O C] [Linear O D] (F : C⥤D) [F.Full] [F.Faithful] [F.Additive] [F.Linear O]
    {X : C} (H : HZero O X) : HZero O (F.obj X) := by
  let e:End (F.obj X)≃ₗ[O] End X:=(LinearEquiv.ofBijective (F.mapLinearMap O)
    ⟨F.map_injective,F.map_surjective⟩).symm
  have eqn : e (𝟙 _)=𝟙 X := by
    apply e.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    exact (F.map_id X).symm
  exact ⟨e.trans H.evaluate,by change H.evaluate (e (𝟙 _))=1;rw [eqn,H.id]⟩

def Stages.doubleH0 : HZero ℤ_[p] (T.right.stage.chars.parity S.onRight) :=
  Z.double.h0 S.onRight (S.fixFlag.trans (congrArg some aligned))

def Stages.fixedH0 : HZero ℤ_[p] (T.fixFlag.integral.obj (T.right.stage.chars.parity S.onRight)) := by
  letI := Z.fixEquivalent
  letI := Z.fixAdd
  letI := Z.fixLinear
  exact alongFunctor T.fixFlag.integral (Z.doubleH0 aligned)

def Stages.refinements : Refinements (O:=ℤ_[p]) T S V :=
  let named:partialName T S.onFlags=some (Layered.triples D):=(partial_label S).trans (congrArg some aligned)
  ⟨Z.both,Z.left,Z.right,Z.first,Z.second,Z.partialIntegral.noNegative Z.cohomology S.onFlags named,
    Z.doubleH0 aligned,Z.fixedH0 aligned⟩

def Stages.openUnion : OpenUnion (full:=full) (x:=x) (w:=w) (objects m) := by
  letI : Z.restrict.Linear ℤ_[p]:=Z.linear
  let closed:=alongFunctor m.push m.h0
  let h0:=along (T.fixFlag.keep _ _ S.fixFlag).some.symm (Z.fixedH0 aligned)
  let lower := Z.excision.closedLower T S m aligned
  exact ⟨Z.restrict,lower,Z.upper,h0,
    along lower closed,Z.opened.point,Z.opened.degree,Z.opened.stalk,Z.opened.dense x,Z.opened.odd,Z.opened.boundary⟩

end MuThree.Application.FlagSmoothStages
