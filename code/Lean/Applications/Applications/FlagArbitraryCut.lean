import Applications.FlagAllAligned
import Applications.FlagOrbitRoute
import Applications.FlagMissingMatching

/-! Proposition 4D.1 for a general web and a prime dividing its integral
matching pairing. The upper orbit may vary with p. We keep the identity of
the selected lifted summand in the result; it is the one used in §4F. -/
noncomputable section
namespace MuThree.Application.FlagArbitraryCut
open CategoryTheory FlagRoute FlagOriginal FlagMultiplicity FlagKwon FlagLongest PermutationRank
open FlagMissingMatching MuThree.MixedHom MuThree.BinaryGeometry.Pairing MuThree.FlagLabels

variable {I J : Type} [DecidableEq I] [DecidableEq J] {n p r D : ℕ} [Fact p.Prime]

/-- All ordinary generic orbit identifications at this cut. The choice of
the image of the five-stage routing is made uniformly, for every surviving
label. There is no selected upper permutation among the assumptions. -/
structure Orbits (I J : Type) [DecidableEq I] [DecidableEq J] (r D : ℕ) where
  flags : FlagOrbitRoute.Orbits J D
  atlas : FlagOrbitRoute.Atlas flags
  dynkin : I ↪ J
  lives (i : I) : flags.visible (dynkin i)
  table : I → Rectangle r 3
  native (i : I) : Orbit (table i) D
  classify (i : I) : FlagOrbitRoute.permutation flags ⟨dynkin i,lives i⟩=(native i).w

def Orbits.survives (O : Orbits I J r D) (i : I) :
    Survives O.atlas.route (O.dynkin i) (O.native i).w :=
  O.classify i ▸ O.atlas.survives (O.dynkin i) (O.lives i)

/-- For any fixed split modular web, the graded coefficient of every pair
of its surviving labels agrees with the rational IC multiplicity on the
full flag. The proof uses the actual cyclotomic quotient and all five
functors, in both the original and the target normalization. -/
theorem coefficient (O : Orbits I J r D) (P : Decomposition I) (T : Rectangle r 3)
    (lattice : GradedReciprocity p T P O.atlas.source.stage O.dynkin) (w x : I) (t : ℤ) :
    P.coeff w x t=FlagTransfer.coeff O.atlas.full.stage.chars (O.native w).w (O.native x).w t :=
  (lattice.transfer w x t).trans (transfer O.atlas.route _ _ _ _ (O.survives x) (O.survives w) t)

theorem arbitrary (RS : Schensted) (O : Orbits I J r D) (support : Support O.atlas.full.stage)
    {H : James.Coordinates D} (F : Coordinates D p H) (coords : F.full=O.atlas.full.stage)
    {C E : Type} [Category.{0} C] [Category.{0} E] [Preadditive C] [Preadditive E]
    [Linear ℚ C] [Linear (ZMod p) E] {F₀ : IntegralPair} {i j} (full : FullAt F₀ i j n)
    (pos : 0<n) (dvd : p∣n)
    {W R : C} {V Rₚ : E} (generic : Fibre ℚ F₀ W R) (residue : Fibre (ZMod p) F₀ V Rₚ)
    (nz : 𝟙 R≠0) (nzp : 𝟙 Rₚ≠0) (schur : ∀e : End R,∃a : ℚ,e=a • 𝟙 R)
    (S : Split I W) (M : Split I V) (x : I) (ordinary : FlagMissingMatching.Labels S R x)
    (modular : FlagMissingMatching.Labels M Rₚ x) (P : Decomposition I) (lift : Lift S M P)
    (lattice : GradedReciprocity p (O.table x) P O.atlas.source.stage O.dynkin)
    (signs : ℕ→Bool) (dimension : D=cutDimension r signs)
    (flow : (O.table x).cols=signedColumns r signs) :
    ∃a : Fin M.N,let w:=(O.native (M.label a)).w; let lower:=Layered.triples D
      M.label a≠x ∧ P.coeff (M.label a) x=one ∧ Strict lower w ∧
      LongestDecreasingBound (word w) 3 ∧ F.polynomial lower w=one := by
  obtain ⟨a,diff,c⟩:=missing p dvd pos full generic residue nz nzp schur S M x ordinary modular P lift
  let b:=M.label a
  have low := matching_permutation RS _ (O.native x) signs dimension flow
  have hne : (O.native x).w≠(O.native b).w :=
    fun eqn=>diff (O.dynkin.injective (FlagRoute.injective (O.survives x) (O.survives b) eqn)).symm
  have oneAt (d) := (coefficient O P _ lattice b x d).symm.trans (DFunLike.congr_fun c d)
  have occurs : 0<FlagTransfer.coeff O.atlas.full.stage.chars (O.native b).w (O.native x).w 0 := by
    rw [oneAt]; change 0<(Finsupp.single 0 1 : Laurent) 0; rw [Finsupp.single_eq_same]; decide
  have order := strict _ support _ _ hne occurs
  refine ⟨a,diff,c,low ▸ order,(arrays _ _ RS).2,?_⟩
  ext d
  rw [←low,F.stalkCoefficient,coords]
  exact oneAt d

end MuThree.Application.FlagArbitraryCut
