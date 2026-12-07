import Applications.FlagIntegralGeometry
import Applications.FlagLocalOrdinary
import Applications.ParityLabels
import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.Tactic

/-! The selected integral lift and the common generic summand in 4F.1.
The existence of a retract is read from an actual graded generic
decomposition. A second generic copy in the complementary integral lift
would give two linearly independent mixed maps into the same original web. -/
noncomputable section
namespace MuThree.Application.FlagRetained
open CategoryTheory Limits FlagTransfer FlagIntegralGeometry
open scoped BigOperators

variable {I C G : Type} [DecidableEq I] [Category.{0} C] [Category.{0} G]
  [Preadditive G] [HasFiniteBiproducts G]

/-- Split off one generic shifted IC from a positive graded coefficient.
The maps are the actual inclusion and projection from the decomposition. -/
theorem generic_retract (A : Characters I C G) (w x : I) (t : ℤ)
    (occurs : 0<coeff A w x t) :
    ∃i : A.IC x t ⟶ A.generic.obj (A.parity w),∃p : A.generic.obj (A.parity w) ⟶ A.IC x t,i≫p=𝟙 _ := by
  obtain ⟨N,l,s,⟨e⟩⟩:=A.split w
  unfold coeff at occurs
  rw [A.iso _ _ e,A.sum] at occurs
  obtain ⟨j,_,nz⟩:=Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt occurs)
  rw [A.basis] at nz
  have yes : l j=x ∧ s j=t := by by_contra no; simp [no] at nz
  let a:=fun k : Fin N=>A.IC (l k) (s k)
  let eqn : a j ≅ A.IC x t := eqToIso (by dsimp [a];rw [yes.1,yes.2])
  exact ⟨eqn.inv≫biproduct.ι a j≫e.inv,e.hom≫biproduct.π a j≫eqn.hom,by simp⟩

/-- The selected and unselected summands are complementary in the given
lattice decomposition. All maps and objects in this lemma are in its
generic fibre. Rank-one generation is on mixed Hom into the *whole* web. -/
theorem no_other {K E : Type} [Field K] [Category.{0} E] [Preadditive E] [Linear K E]
    {R W M Z : E} (nz : 𝟙 R≠0) (f : R⟶W) (rank : ∀a : R⟶W,∃c : K,a=c • f)
    (inc : M⟶W) (pr : W⟶M) (s : Z⟶W) (q : W⟶Z)
    (leftId : inc≫pr=𝟙 M) (off : inc≫q=0) (rightId : s≫q=𝟙 Z)
    (inside : ∃i : R⟶M,∃p : M⟶R,i≫p=𝟙 R) :
    ¬∃i : R⟶Z,∃p : Z⟶R,i≫p=𝟙 R := by
  obtain ⟨i,p,split⟩:=inside
  rintro ⟨j,t,other⟩
  obtain ⟨a,h⟩:=rank (i≫inc)
  obtain ⟨b,g⟩:=rank (j≫s)
  have an : a≠0 := by
    intro zero
    have bad:=congrArg (fun k : R⟶W=>k≫pr≫p) h
    exact nz (by simpa [Category.assoc,←Category.assoc inc,leftId,split,zero] using bad)
  have kill : f≫q=0 := by
    have eqn:=congrArg (fun k : R⟶W=>k≫q) h
    simp only [Category.assoc,off,comp_zero,Linear.smul_comp] at eqn
    exact (smul_eq_zero.mp eqn.symm).resolve_left an
  have bad:=congrArg (fun k : R⟶W=>k≫q≫t) g
  exact nz (by simpa [Category.assoc,←Category.assoc s,rightId,other,Linear.smul_comp,←Category.assoc f,kill] using bad)

/-- The common Dynkin source top is selected with its actual biproduct
maps from the normalized diagonal of the ordinary generic fibre. -/
def source {K : Type} [Field K] [Linear K G] (A : Characters I C G)
    (x w : I) (diagonal : coeff A x x 0=1) (schur : ∀a : End (A.IC x 0),∃k : K,a=k • 𝟙 _) :
    Source K := by
  let existsRetract:=generic_retract A x x 0 (by omega)
  exact ⟨C,G,A.generic,A.parity x,A.parity w,A.IC x 0,existsRetract.choose,
    existsRetract.choose_spec.choose,existsRetract.choose_spec.choose_spec,schur⟩

/-- Non-vanishing in the cyclotomic branch on the *ordinary* generic
projective with a surviving simple head. The quotient module really is
P/JP, independently of the comparison ideal being studied. -/
theorem quotient_live {A : Type} [Ring A] {P S : ModuleCat A} (H : Labels.Cover P S)
    (J : Set A) (hom : Labels.Graded H.part (Labels.idealAction J P))
    (survives : Labels.Killed J S) :
    𝟙 (ModuleCat.of A (P ⧸ Labels.idealAction J P))≠0 := by
  have proper := (Labels.head_test H J hom).mpr survives
  intro zero
  apply proper
  apply top_unique
  intro v _
  have killed:=ModuleCat.hom_ext_iff.mp zero
  have eqn : (Submodule.Quotient.mk v : P ⧸ Labels.idealAction J P)=0 := by
    simpa using DFunLike.congr_fun killed (Submodule.Quotient.mk v)
  exact (Submodule.Quotient.mk_eq_zero _).mp eqn

/-- A stalk of rational rank one at the retained stratum detects a nonzero
identity in the flag branch. The target category need only have a stalk
functor at the indicated point. -/
theorem open_live {E A : Type} [Category.{0} E] [Category.{0} A] [Preadditive E] [Preadditive A]
    (S : E⥤A) [S.Additive] (X : E) (point : A) (one : 𝟙 point≠0) (base : S.obj X ≅ point) :
    𝟙 X≠0 := by
  intro zero
  have eqn:=congrArg (fun f : End X=>base.inv≫S.map f≫base.hom) zero
  exact one (by simpa using eqn)

end MuThree.Application.FlagRetained
