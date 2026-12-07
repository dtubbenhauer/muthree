import Applications.FlagPhysicalHomChange
import Applications.FlagWholeLift
import Applications.FlagEveryCut

/-! The integral, generic and residue decompositions of the same fixed
foam web on its actual arcs, read after functorial coefficient extension
through the splitting valuation ring. -/
noncomputable section
namespace MuThree.Application.FlagPrimitiveLift
open CategoryTheory Limits FlagTransfer FlagMultiplicity FlagGeomBranches FlagIntegralGeometry
open FlagMissingMatching FlagSelectedLift FlagMatchingScalars
open MuThree.MixedHom MuThree.BinaryGeometry.Pairing

variable {O K I C G : Type} [CommRing O] [Field K] [Algebra O K] [CharZero K] [DecidableEq I]
  [Category.{0} C] [Preadditive C] [Linear O C] [HasFiniteBiproducts C] [IsIdempotentComplete C]
  [Category.{0} G] [Preadditive G] [Linear K G] [HasFiniteBiproducts G]

open scoped TensorProduct

/-- Shift functors and extension of both *integral* homogeneous Hom groups.
The opposite signs reflect whether the matching is the source or target. -/
structure Homogeneous {V : Type} [Category.{0} V] [Preadditive V] (k : Type) [Field k]
    [Linear k V] (Q : FlagEveryCut.MixedGroups) (models : GradedModels I V) (R W : V) where
  shift (t : ℤ) : V ⥤ V
  moved (i : I) (t : ℤ) : models.obj i t ≅ (shift t).obj (models.obj i 0)
  incChange (d : ℤ) : k ⊗[ℤ] Q.inc d ≃ₗ[k] ((shift d).obj R ⟶ W)
  prChange (d : ℤ) : k ⊗[ℤ] Q.pr (-d) ≃ₗ[k] (W ⟶ (shift d).obj R)

def Homogeneous.labels {V k : Type} [Category.{0} V] [Preadditive V] [Field k] [Linear k V]
    {Q : FlagEveryCut.MixedGroups} {M : GradedModels I V} {R W : V}
    (H : Homogeneous k Q M R W) (S : Split I W) (x : I)
    (matchIso : R ≅ M.obj x 0) (named : ∀j,S.object j ≅ M.obj (S.label j) (S.shift j)) :
    FlagMissingMatching.Labels S R x := by
  apply from_graded S x M matchIso named
  · intro d hd f
    let e:=H.moved x d ≪≫ (H.shift d).mapIso matchIso.symm
    haveI:=Q.incBelow d hd
    have h:e.inv ≫ f=0:=(H.incChange d).symm.injective (Subsingleton.elim _ _)
    simpa using congrArg (fun g=>e.hom ≫ g) h
  · intro d hd f
    let e:=H.moved x d ≪≫ (H.shift d).mapIso matchIso.symm
    haveI:=Q.prBelow (-d) (by omega)
    have h:f ≫ e.hom=0:=(H.prChange d).symm.injective (Subsingleton.elim _ _)
    simpa using congrArg (fun g=>g ≫ e.inv) h

def ordinaryModels (A : Characters I C G) : GradedModels I G where
  obj:=A.IC
  unique a b r t:=by
    constructor
    · rintro ⟨e⟩
      have eqn:=congrFun (congrFun (A.iso _ _ e) b) t
      simp only [A.basis, and_self, if_true] at eqn
      by_contra h
      simp [h] at eqn
    · rintro ⟨rfl,rfl⟩
      exact ⟨Iso.refl _⟩
  alive:=FlagNormalizedBranch.regularIC A

structure Model (A : Characters I C G) (P : Decomposition I) (x : I) (F : IntegralPair)
    (W : C) {k : ℕ} {Ports : Type} (arcs : Arcs k Ports) where
  coefficients : FlagPhysicalHomChange.Coefficients O K F (A.parity x) W A.generic arcs
  ordinary : Split I (A.generic.obj W)
  genericBasis (a) : ordinary.object a ≅ A.IC (ordinary.label a) (ordinary.shift a)
  E : Type
  [cat : Category.{0} E]
  [add : Preadditive E]
  residue : E
  modular : Split I residue
  lift : Integral A W P modular
  character (a b d) : P.coeff a b d=coeff A a b d
attribute [instance] Model.cat Model.add

variable {A : Characters I C G} [A.generic.Additive] {P : Decomposition I} {x : I} {F : IntegralPair}
  {W : C} {k : ℕ} {Ports : Type} {arcs : Arcs k Ports}
  (D : Model (O:=O) (K:=K) A P x F W arcs)

/-- The lower generic simple is read from the ordinary degree-zero
diagonal of the whole label system. Its retract is the entire matching
because the computed circle ring has scalar endomorphisms. -/
def Model.lower : A.generic.obj (A.parity x) ≅ A.IC x 0 := by
  have h : 0<coeff A x x 0 := by rw [←D.character,P.diagonal];decide
  let includes:=FlagRetained.generic_retract A x x 0 h
  let i:=Classical.choose includes
  let p:=Classical.choose (Classical.choose_spec includes)
  have split : i≫p=𝟙 _:=Classical.choose_spec (Classical.choose_spec includes)
  have other:=FlagScalar.scalar_retract (K:=K) i p split (FlagNormalizedBranch.regularIC A x 0) D.coefficients.comparison.hk.scalar
  exact ⟨p,i,other,split⟩

def Model.splittings (labels : Labels D.ordinary (A.generic.obj (A.parity x)) x) :
    FlagWholeLift.Decompositions (O:=O) (K:=K) A P x F W :=
  ⟨D.coefficients.comparison.integral,D.coefficients.comparison.generic,D.ordinary,
    labels,D.genericBasis,
    D.lower,D.E,D.residue,D.modular,D.lift,D.character⟩

/-- For the physical family both canonical-flow characters occur in degree
zero. Every summand of the generic web therefore has shift zero. -/
def Model.labelsOfUnshiftedCharacter (vanish : ∀i d, d≠0 → A.count (A.generic.obj W) i d=0) :
    Labels D.ordinary (A.generic.obj (A.parity x)) x := by
  let S := D.ordinary
  have unshifted (a : Fin S.N) : S.shift a=0 := by
    by_contra nonzero
    have total := vanish (S.label a) (S.shift a) nonzero
    rw [A.iso _ _ (decomposition S), A.sum] at total
    have le := Finset.single_le_sum
      (f := fun j => A.count (S.object j) (S.label a) (S.shift a))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    rw [total] at le
    change A.count (D.ordinary.object a) (S.label a) (S.shift a) ≤ 0 at le
    rw [A.iso _ _ (D.genericBasis a), A.basis] at le
    change (if S.label a=S.label a ∧ S.shift a=S.shift a then 1 else 0) ≤ 0 at le
    simp at le
  refine {identifies := ?_, shiftedId := ?_, negativeInc := ?_, negativePr := ?_}
  · intro j
    constructor
    · rintro ⟨e⟩
      exact ((ordinaryModels A).unique ..).mp ⟨(D.genericBasis j).symm ≪≫ e.symm ≪≫ D.lower⟩
    · rintro ⟨h,z⟩
      exact ⟨D.lower ≪≫ eqToIso (by rw [h,z]) ≪≫ (D.genericBasis j).symm⟩
  · intro j _ zero
    let e:=D.genericBasis j
    have eqn:=congrArg (fun f : End (S.object j) => e.inv ≫ f ≫ e.hom) zero
    exact (ordinaryModels A).alive _ _ (by simpa using eqn)
  · intro j _ neg _
    exact (neg.ne (unshifted j)).elim
  · intro j _ pos _
    exact (pos.ne' (unshifted j)).elim

def Model.integralH0 : HZero O (A.parity x) := D.coefficients.comparison.h0

def Model.genericH0 : HZero K (A.generic.obj (A.parity x)) := D.coefficients.comparison.hk

end MuThree.Application.FlagPrimitiveLift
