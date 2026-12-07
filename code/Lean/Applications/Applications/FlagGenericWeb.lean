import Applications.FlagOrderMultiplicity
import Mathlib.Tactic

/-! Generic summands of the actual signed web in Lemma 4D.2. From its
integral saturated order and the *unshifted* canonical-flow term in MPT
Proposition 5.27, we recover the complete generic character of both webs.
The Bruhat and flag transfer themselves are separate statements. -/
noncomputable section
namespace MuThree.Application.FlagOrderMultiplicity
open CategoryTheory Limits Idempotents FlagMultiplicity OrderCategory
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {I A C : Type} [DecidableEq I] [Ring A] [Category.{0} C] [Preadditive C] [HasFiniteBiproducts C]

/-- Over characteristic zero each shifted indecomposable graded projective
is a single ordinary canonical basis vector with its shift (MPT Theorem
5.31). The two separate character inputs below only assert that the indexed
basis term occurs in its own web, as in MPT Proposition 5.27. -/
structure Ordinary (I C : Type) [DecidableEq I] [Category.{0} C] [Preadditive C] [HasFiniteBiproducts C] where
  char : Karoubi C → I → ℤ → ℕ
  invariant (V W : Karoubi C) (e : Nonempty (V ≅ W)) : char V=char W
  add (V W : Karoubi C) (a d) : char (V ⊞ W) a d=char V a d+char W a d
  simple (V : Karoubi C) (indecomp : Indecomposable V) : ∃i : I, ∃ t : ℤ,∀a d,char V a d=atom i a (d-t)

private theorem select_atom (i x : I) (t : ℤ) (occurs : 0<atom i x (0-t)) : i=x ∧ t=0 := by
  by_cases same : i=x <;> by_cases zero : t=0 <;> simp_all [atom]

theorem generic_web {K : Type} [Field K] [Linear K C] {z : A} (B : Orders.Standard z)
    (n : ℕ) (hn : (n:K)≠0) (sq : z*z=(n:ℤ) • z) {W R : C} (M : Matching (K:=K) z n W R)
    (G : Ordinary I C) (x w : I) (different : x≠w)
    (flowR : 0<G.char ((toKaroubi C).obj R) x 0) (flowW : 0<G.char ((toKaroubi C).obj W) w 0) :
    (∀a d,G.char ((toKaroubi C).obj R) a d=atom x a d) ∧
    ∀a d,G.char ((toKaroubi C).obj W) a d=atom x a d+atom w a d := by
  obtain ⟨P,eR,r,b,_,eW⟩:=surviving B n sq M.change hn M.incl M.proj M.small M.large
  obtain ⟨i,s,lower⟩:=G.simple P r
  rw [G.invariant _ _ eR,lower] at flowR
  obtain ⟨rfl,rfl⟩ := select_atom i x s flowR
  obtain ⟨c,t,upper⟩:=G.simple P.complement b
  rw [G.invariant _ _ eW,G.add,lower,upper] at flowW
  simp only [atom,sub_zero,different,false_and,if_false,zero_add] at flowW
  obtain ⟨rfl,rfl⟩ := select_atom c w t flowW
  constructor
  · intro a d; rw [G.invariant _ _ eR,lower,sub_zero]
  · intro a d; rw [G.invariant _ _ eW,G.add,lower,upper,sub_zero]

/-- Combining the saturated order over both fields with the generic flow
labels fixes the same two labels for every residue characteristic. The two
last equalities are the usual definition of Brauer characters on two specified
integral projectives via their given lifts. -/
theorem indicator {K L E : Type} [Field K] [Field L] [CharZero L]
    [Category.{0} E] [Preadditive E] [HasFiniteBiproducts E] [Linear L E] [Linear K C]
    {z : A} (B : Orders.Standard z) (n p : ℕ) (hn : n≠0) [CharP K p] (sq : z*z=(n:ℤ) • z)
    {W R : C} {W₀ R₀ : E} (M : Matching (K:=K) z n W R) (N : Matching (K:=L) z n W₀ R₀)
    (P : Brauer I C) (G : Ordinary I E) (x w : I) (different : x≠w)
    (lowerLabel : Nonempty ((toKaroubi C).obj R ≅ P.projective x))
    (flowR : 0<G.char ((toKaroubi E).obj R₀) x 0) (flowW : 0<G.char ((toKaroubi E).obj W₀) w 0)
    (latticeR : P.char ((toKaroubi C).obj R)=G.char ((toKaroubi E).obj R₀))
    (latticeW : P.char ((toKaroubi C).obj W)=G.char ((toKaroubi E).obj W₀)) :
    P.coefficients.coeff w x=if p∣n then one else 0 := by
  obtain ⟨lower,upper⟩:=generic_web B n (Nat.cast_ne_zero.mpr hn) sq N G x w different flowR flowW
  exact coefficient B n p sq M P x w different lowerLabel (latticeR ▸ lower) (latticeW ▸ upper)

end MuThree.Application.FlagOrderMultiplicity
