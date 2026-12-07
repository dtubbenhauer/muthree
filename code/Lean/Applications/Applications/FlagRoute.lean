import Applications.FlagTransfer
import Applications.FlagPullbackLocal
import Applications.FlagKwon
import Applications.FlagICTorsion
import Applications.JamesComparison
import Mathlib.Tactic

/-! The five geometric functors of Proposition 4D.1. Objects in every
stage have an integral model and an ordinary IC character. Keeping both
labels throughout the route retains the full graded coefficient. -/
noncomputable section
namespace MuThree.Application.FlagRoute
open CategoryTheory Limits FlagTransfer FlagMultiplicity PermutationRank FlagKwon

structure Stage (I : Type) [DecidableEq I] where
  C : Type
  K : Type
  [c : Category.{0} C]
  [k : Category.{0} K]
  [add : Preadditive K]
  [bip : HasFiniteBiproducts K]
  chars : Characters I C K
attribute [instance] Stage.c Stage.k Stage.add Stage.bip

structure Indexed where
  I : Type
  [dec : DecidableEq I]
  stage : Stage I
attribute [instance] Indexed.dec

structure Route (I : Type) [DecidableEq I] (D : ℕ) (full : Stage (Perm D)) where
  dynkin : Stage I
  opened : Indexed
  flags : Indexed
  left : Indexed
  right : Indexed
  restrict : Transport dynkin.chars opened.stage.chars
  descend : Transport opened.stage.chars flags.stage.chars
  refineLeft : Transport flags.stage.chars left.stage.chars
  refineRight : Transport left.stage.chars right.stage.chars
  fixFlag : Transport right.stage.chars full.chars

variable {I : Type} [DecidableEq I] {D : ℕ} {full : Stage (Perm D)}

/-- The normalized open restrictions and the two smooth refinements send the
support through the corresponding orbit. The terminal label is the actual
permutation of the full-flag orbit. -/
structure Survives (R : Route I D full) (i : I) (y : Perm D) where
  onOpen : R.opened.I
  onFlags : R.flags.I
  onLeft : R.left.I
  onRight : R.right.I
  restrict : R.restrict.label i=some onOpen
  descend : R.descend.label onOpen=some onFlags
  refineLeft : R.refineLeft.label onFlags=some onLeft
  refineRight : R.refineRight.label onLeft=some onRight
  fixFlag : R.fixFlag.label onRight=some y

theorem transfer (R : Route I D full) (i j : I) (x w : Perm D)
    (S : Survives R i x) (T : Survives R j w) (k : ℤ) :
    coeff R.dynkin.chars j i k=coeff full.chars w x k := by
  exact (graded _ _ R.restrict _ _ _ _ T.restrict S.restrict k).trans
    ((graded _ _ R.descend _ _ _ _ T.descend S.descend k).trans
    ((graded _ _ R.refineLeft _ _ _ _ T.refineLeft S.refineLeft k).trans
    ((graded _ _ R.refineRight _ _ _ _ T.refineRight S.refineRight k).trans
    (graded _ _ R.fixFlag _ _ _ _ T.fixFlag S.fixFlag k))))

theorem injective {R : Route I D full} {i j : I} {x w : Perm D}
    (S : Survives R i x) (T : Survives R j w) (h : x=w) : i=j := by
  subst w
  have a:=R.fixFlag.injective _ _ _ S.fixFlag T.fixFlag
  have b:=R.refineRight.injective _ _ _ S.refineRight (T.refineRight.trans (congrArg some a.symm))
  have c:=R.refineLeft.injective _ _ _ S.refineLeft (T.refineLeft.trans (congrArg some b.symm))
  have e:=R.descend.injective _ _ _ S.descend (T.descend.trans (congrArg some c.symm))
  exact R.restrict.injective _ _ _ S.restrict (T.restrict.trans (congrArg some e.symm))

/-- The character theorem identifies each graded full-flag coordinate with
the multiplicity of the shifted rational IC in the parity lift. The equality
for the specialization holds for all entries of the change-of-basis matrix. -/
structure Coordinates (D : ℕ) (p : ℕ) (H : James.Coordinates D) where
  full : Stage (Perm D)
  polynomial : Perm D → Perm D → Laurent
  stalkCoefficient (x w : Perm D) (t : ℤ) : polynomial x w t=coeff full.chars w x t
  evaluate (x w) : H.change p x w=weight (polynomial x w)

structure Support (F : Stage (Perm D)) where
  stalk : F.K → Perm D → ℕ
  invariant (Y Z : F.K) (e : Nonempty (Y ≅ Z)) : stalk Y=stalk Z
  add (N : ℕ) (Y : Fin N → F.K) (s) : stalk (⨁Y) s=∑i,stalk (Y i) s
  diagonal (i : Perm D) (t : ℤ) : 0<stalk (F.chars.IC i t) i
  closure (w s : Perm D) (outside : ¬Bruhat s w) : stalk (F.chars.generic.obj (F.chars.parity w)) s=0

theorem strict (F : Stage (Perm D)) (P : Support F) (x w : Perm D) (diff : x≠w)
    (h : 0<coeff F.chars w x 0) : Strict x w :=
  strict_of_occurrence F.chars diff P.stalk P.invariant P.add P.diagonal (P.closure w) h

variable {p : ℕ} [Fact p.Prime] {Ic : FlagICTorsion.IntegralGroups D}

/-- The ordinary IC on the complete DVR and its usual base-change and
parity-uniqueness statements. All objects, functors and rational multiplicities
are shared with the preceding transfer. -/
structure IntegralIC (F : Stage (Perm D)) (Ic : FlagICTorsion.IntegralGroups D) where
  localData : FlagICTorsion.LocalData p D Ic
  ordinary : Perm D → F.C
  genericIC (w : Perm D) : F.chars.generic.obj (ordinary w) ≅ F.chars.IC w 0
  uniqueness (w : Perm D) : FlagICTorsion.IsParity p D Ic localData w →
    Nonempty (ordinary w ≅ F.chars.parity w)

theorem torsion {F : Stage (Perm D)} (P : IntegralIC (p:=p) F Ic) (x w : Perm D)
    (different : x≠w) (h : coeff F.chars w x 0≠0) :
    ∃y s k,FlagICTorsion.torsion p (Ic w y s k) := by
  let R : FlagICTorsion.Recognition p Ic P.localData F.C F.K :=
    ⟨P.ordinary,F.chars.parity,F.chars.generic,fun w=>F.chars.IC w 0,P.genericIC,P.uniqueness,
      F.chars.count,F.chars.iso,fun w x j=>by simp only [F.chars.basis,atom,eq_comm (a:=(0:ℤ))]⟩
  exact FlagICTorsion.ordinary_torsion p Ic P.localData R w x different.symm 0 h

end MuThree.Application.FlagRoute
