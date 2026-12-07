import Applications.PadicTorsion
import Applications.PermutationRank
import Applications.FlagMultiplicity
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.Tactic

/-! Ordinary integral intersection cohomology in Theorem 1C.1, as
distinct from the local form of a parity complex. The stalk or costalk
is an actual finitely generated abelian group. The field-of-fractions
stalks detect parity in the absence of p-torsion. -/
noncomputable section
namespace MuThree.Application.FlagICTorsion
open CategoryTheory TensorProduct
open scoped TensorProduct
variable (p : ℕ) [Fact p.Prime]

/-- Torsion in an integral local group means a nonzero vector killed
by p. All degrees, strata, and the * and ! restrictions are allowed. -/
def torsion (M : Type) [AddCommGroup M] := ∃g : M,g≠0 ∧ p • g=0

theorem no_p_torsion_complete {M : Type} [AddCommGroup M] (h : ¬torsion p M)
    (z : ℤ_[p] ⊗[ℤ] M) (ann : p • z=0) : z=0 := by
  obtain ⟨g,hg,eq⟩ := Primary.lift_torsion p 1 z (by simpa using ann)
  have zero : g=0 := by
    by_contra nz
    exact h ⟨g,nz,by simpa using hg⟩
  simpa [zero] using eq.symm

/-- Over the p-adic DVR, injectivity of p on an individual group rules
out torsion by *every* nonzero scalar. -/
theorem dvr_no_zero_smul (M : Type) [AddCommGroup M] [Module ℤ_[p] M]
    (regular : ∀z : M,p • z=0 → z=0) : NoZeroSMulDivisors ℤ_[p] M := by
  constructor
  intro c x hx
  by_cases hc : c=0
  · exact Or.inl hc
  right
  have pp (k : ℕ) (y : M) (hh : (p:ℤ_[p])^k • y=0) : y=0 := by
    induction k with
    | zero => simpa using hh
    | succ k ih =>
      rw [pow_succ',mul_smul] at hh
      exact ih (regular _ (by simpa only [Nat.cast_smul_eq_nsmul] using hh))
  rw [PadicInt.unitCoeff_spec hc,mul_smul] at hx
  have cancel := congrArg (fun y : M => (((PadicInt.unitCoeff hc)⁻¹:ℤ_[p]ˣ):ℤ_[p]) • y) hx
  simp only [smul_smul,←mul_assoc,Units.inv_mul,one_mul,smul_zero] at cancel
  exact pp _ _ cancel

theorem zero_of_generic {M : Type} [AddCommGroup M] [Module ℤ_[p] M] [Module.Finite ℤ_[p] M]
    (regular : ∀z : M,p • z=0 → z=0) (zero : Subsingleton (ℚ_[p] ⊗[ℤ_[p]] M)) :
    Subsingleton M := by
  letI := dvr_no_zero_smul p M regular
  letI : Module.Free ℤ_[p] M := Module.free_of_finite_type_torsion_free'
  let inc := Algebra.linearMap ℤ_[p] ℚ_[p]
  have inj := Module.Flat.rTensor_preserves_injective_linearMap (M:=M) inc
    (IsFractionRing.injective ℤ_[p] ℚ_[p])
  letI := zero
  exact (inj.comp (TensorProduct.lid ℤ_[p] M).symm.injective).subsingleton

inductive Restriction | stalk | costalk deriving DecidableEq
abbrev Perm := PermutationRank.Perm

/-- Normalized ordinary integral IC local cohomology at each Schubert cell. -/
abbrev IntegralGroups (D : ℕ) := Perm D → Perm D → Restriction → ℤ → AddCommGrp.{0}

/-- Generic vanishing on the incorrect parity is used on the actual
completed stalks and costalks. No occurrence in a parity complex's
local form is assumed. -/
structure LocalData (D : ℕ) (I : IntegralGroups D) where
  degree : Perm D → ℤ
  finite (w x s j) : Module.Finite ℤ_[p] (ℤ_[p] ⊗[ℤ] (I w x s j))
  genericParity (w x s j) (wrong : Odd (j - degree w)) :
    Subsingleton (ℚ_[p] ⊗[ℤ_[p]] (ℤ_[p] ⊗[ℤ] (I w x s j)))

def IsParity (D : ℕ) (I : IntegralGroups D) (data : LocalData p D I) (w : Perm D) :=
  ∀(x : Perm D) (s : Restriction) (j : ℤ), Module.Free ℤ_[p] (ℤ_[p] ⊗[ℤ] (I w x s j)) ∧
    (Odd (j-data.degree w) → Subsingleton (ℤ_[p] ⊗[ℤ] (I w x s j)))

/-- Rational parity of ordinary IC plus absence of integral p-torsion
imply parity of its complete integral extension. This supplies the
local implication in Williamson's proof of Theorem 3.7. -/
theorem parity_of_no_torsion {D : ℕ} (I : IntegralGroups D) (L : LocalData p D I)
    (w : Perm D) (free : ¬∃x s j,torsion p (I w x s j)) : IsParity p D I L w := by
  intro x s j
  have regular := no_p_torsion_complete p (M:=I w x s j) (fun bad=>free ⟨x,s,j,bad⟩)
  letI := L.finite w x s j
  letI := dvr_no_zero_smul p _ regular
  exact ⟨Module.free_of_finite_type_torsion_free',fun d=>zero_of_generic p regular (L.genericParity w x s j d)⟩

/-- Generic decomposition into ordinary normalized intersection
complexes is expressed in the actual split character coordinates.
BBD supplies the simple generic IC and JMW the unique normalized
parity extension. These categorical inputs are independent of all
coefficients, cuts, primes dividing n, and chosen lower labels. -/
structure Recognition {D : ℕ} (I : IntegralGroups D) (L : LocalData p D I)
    (C K : Type) [Category.{0} C] [Category.{0} K] where
  ordinary : Perm D → C
  parity : Perm D → C
  generic : C ⥤ K
  IC : Perm D → K
  change (w : Perm D) : generic.obj (ordinary w) ≅ IC w
  unique (w : Perm D) : IsParity p D I L w → Nonempty (ordinary w ≅ parity w)
  char : K → Perm D → ℤ → ℕ
  iso (X Y : K) (e : X ≅ Y) : char X=char Y
  unit (w x : Perm D) (j : ℤ) : char (IC w) x j=FlagMultiplicity.atom w x j

/-- For *this* upper label a lower generic IC constituent forces
ordinary integral IC to have a stalk or costalk containing p-torsion. -/
theorem ordinary_torsion {D : ℕ} (I : IntegralGroups D) (L : LocalData p D I)
    {C K : Type} [Category.{0} C] [Category.{0} K] (R : Recognition p I L C K)
    (w x : Perm D) (diff : w≠x) (j : ℤ) (extra : R.char (R.generic.obj (R.parity w)) x j≠0) :
    ∃y s k, torsion p (I w y s k) := by
  by_contra absent
  obtain ⟨e⟩ := R.unique w (parity_of_no_torsion p I L w absent)
  have eqn := R.iso _ _ ((R.generic.mapIso e).symm ≪≫ R.change w)
  apply extra
  rw [eqn,R.unit]
  simp [FlagMultiplicity.atom,diff]

end MuThree.Application.FlagICTorsion
