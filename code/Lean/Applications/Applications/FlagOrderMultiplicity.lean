import Applications.FlagMultiplicity
import Applications.OrderSplitting
import Mathlib.CategoryTheory.Shift.Basic
import Mathlib.Tactic

/-! At a fixed arbitrary cut of an original chain or binary web, pass
from its actual integral endomorphism order to its modular ordinary-basis
coefficient. The complementary modular label and shift are derived by the
two-summand argument. The same ordinary upper label works at every prime. -/
noncomputable section
namespace MuThree.Application.FlagOrderMultiplicity
open CategoryTheory Limits Idempotents FlagMultiplicity OrderCategory
open scoped TensorProduct
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {I A C K : Type} [DecidableEq I] [Ring A] [Field K]
  [Category.{0} C] [Preadditive C] [HasFiniteBiproducts C] [Linear K C]

/-- The split projective Brauer character, over a complete valuation
ring: lifting projectives, passing to the generic fibre and reading
graded simple-projective multiplicities. Its shift and additivity laws
are uniform for every individual projective. Classification of residue
indecomposables is the usual graded categorification dictionary. -/
structure Brauer (I C : Type) [DecidableEq I] [Category.{0} C] [Preadditive C] [HasFiniteBiproducts C] where
  shifts : ℤ → Karoubi C ⥤ Karoubi C
  projective : I → Karoubi C
  coefficients : Decomposition I
  char : Karoubi C → I → ℤ → ℕ
  invariant (V W : Karoubi C) (e : Nonempty (V ≅ W)) : char V=char W
  add (V W : Karoubi C) (x d) : char (V ⊞ W) x d=char V x d+char W x d
  graded (t : ℤ) (b x : I) (d : ℤ) : char ((shifts t).obj (projective b)) x d=coefficients.coeff b x (d-t)
  normalized (b x : I) (d : ℤ) : char (projective b) x d=coefficients.coeff b x d
  classification (V : Karoubi C) (indecomp : Indecomposable V) : ∃ b : I, ∃t : ℤ,Nonempty (V ≅ (shifts t).obj (projective b))

/-- Actual maps obtained by scalar extension of the matching foam and
its reverse. The first equation fixes the normalization of the other;
the scalar can be chosen positive by reversing one sign integrally. -/
structure Matching (z : A) (n : ℕ) (W R : C) where
  change : Change (A:=A) (K:=K) W
  incl : R ⟶ W
  proj : W ⟶ R
  small : incl ≫ proj=(n:K) • 𝟙 R
  large : proj ≫ incl=change.ringEquiv ((1:K)⊗ₜ[ℤ] z)

/-- The role of the two generic canonical-flow labels, after MPT 5.27
and 5.31 have identified them, is confined to the characteristic-zero
characters in this statement. No label or shift of the modular complement
is supplied. The bad and good fibres are calculated from the saturated
order and its two actual matching maps. -/
theorem coefficient {z : A} (B : Orders.Standard z) (n p : ℕ) [CharP K p]
    (sq : z*z=(n:ℤ) • z) {W R : C} (M : Matching (K:=K) z n W R)
    (P : Brauer I C) (x w : I) (different : x≠w)
    (lowerLabel : Nonempty ((toKaroubi C).obj R ≅ P.projective x))
    (genericLower : ∀i d,P.char ((toKaroubi C).obj R) i d=atom x i d)
    (genericWeb : ∀i d,P.char ((toKaroubi C).obj W) i d=atom x i d+atom w i d) :
    P.coefficients.coeff w x=if p∣n then one else 0 := by
  apply two_summands P.coefficients x w different
  · intro a d
    rw [←P.normalized,←P.invariant _ _ lowerLabel,genericLower]
  · intro bad
    have indecomp := dividing B n sq W M.change p bad
    obtain ⟨i,t,e⟩ := P.classification _ indecomp
    refine ⟨i,t,?_⟩
    intro a d
    rw [←P.graded,←P.invariant _ _ e,genericWeb]
  · intro good
    have nz : (n:K)≠0 := fun zero=>good ((CharP.cast_eq_zero_iff K p n).mp zero)
    obtain ⟨Q,same,_,other,_,split⟩ := surviving B n sq M.change nz M.incl M.proj M.small M.large
    obtain ⟨i,t,iso⟩ := P.classification _ other
    refine ⟨i,t,?_⟩
    intro a d
    rw [←genericWeb,P.invariant _ _ split,P.add,←P.invariant _ _ same,genericLower,P.invariant _ _ iso,P.graded]

end MuThree.Application.FlagOrderMultiplicity
