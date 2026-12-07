import Applications.Windows
import Applications.Descent

noncomputable section
namespace MuThree.Application

open Guralnick Cohomology HighestWeight
open Affine Affine.Windows

/-- For any minimal right finite-coset representative u, normalize the
spherical parabolic coefficient at e using the ordinary polynomial at
(w₀,w₀u⁻¹). The next two group identities are the usual invariance
under inversion and length additivity for a minimal representative.
The argument y of 'parabolic' is the actual second (dominant) index. -/
structure ParabolicLaws (m : ℕ) (D : KLWindows m) where
  parabolic : Window (2*m+1) → ℕ → ℕ
  minimal_formula : ∀ u, Increasing u → ∀ d : ℕ,
    parabolic u.inverse d = normalizeCoeff (D.polynomial D.longest
      ((right u (Perm.reverse _)).inverse)) (D.coxLength u) d
  inversion : ∀ c, D.polynomial D.longest c.inverse = D.polynomial D.longest c
  longest_length : ∀ u, Increasing u → D.coxLength (right u (Perm.reverse _)) =
    D.coxLength u + D.coxLength D.longest
  rightMax : ∀ u : Window (2*m+1), Increasing u → ∀ g,
    Bruhat (right (right u (Perm.reverse _)) g) (right u (Perm.reverse _))

theorem ordinary_eq_parabolic (m : ℕ) (D : KLWindows m) (L : ParabolicLaws m D)
    (u : Window (2*m+1)) (hu : Increasing u) (d : ℕ) :
    L.parabolic u.inverse d = normalizeCoeff (D.polynomial D.longest (right u (Perm.reverse _)))
      ((D.coxLength (right u (Perm.reverse _)):ℤ)-D.coxLength D.longest) d := by
  rw [L.minimal_formula u hu, L.inversion, L.longest_length u hu, Nat.cast_add, add_sub_cancel_right]

/-- The uniform inputs on split SL of odd degree. The highest weight is
arbitrary in the constructors and the finite comparison. The Andersen
formula specializes y to the identity, allowing every increasing u and
every positive degree. The BNP comparison uses the principal block, a
restricted regular highest weight and its stated prime bound. -/
structure AlgebraicLaws (m : ℕ) (D : KLWindows m) (L : ParabolicLaws m D) where
  characterCutoff : ℕ
  highest : ∀ (p : ℕ) [Fact p.Prime] (wt : Weights.RootLattice (2*m+1)),
    Restricted (p:=p) wt.val → ∃ A : Rep (PrimeClosure p) (SL (2*m+1) (PrimeClosure p)),
    SimpleHighestWeight A wt.val ∧ RationalCohomology.IsPolynomialRepresentation A
  primeForm : ∀ (p : ℕ) [Fact p.Prime] (wt : Weights.RootLattice (2*m+1))
    (A : Rep (PrimeClosure p) (SL (2*m+1) (PrimeClosure p))),
    SimpleHighestWeight A wt.val → RationalCohomology.IsPolynomialRepresentation A →
    Restricted (p:=p) wt.val → wt.val≠0 →
    ∃ B : Rep (ZMod p) (SL (2*m+1) (ZMod p)), FiniteDimensional (ZMod p) B ∧
      AbsolutelyIrreducible B ∧ B.ρ≠1 ∧ Nonempty (FieldForm p B (restrictPrime _ p A))
  andersen : ∀ (p : ℕ) [Fact p.Prime], characterCutoff<p → ∀ u, Increasing u →
    ∀ (A : Rep (PrimeClosure p) (SL (2*m+1) (PrimeClosure p))),
    SimpleHighestWeight A (Weight.inverseDotZero m p u) →
    RationalCohomology.IsPolynomialRepresentation A →
    Restricted (p:=p) (Weight.inverseDotZero m p u) →
    ∀ j, rationalDimension A j = L.parabolic u.inverse (j+1)
  bnp : ∀ (p : ℕ) [Fact p.Prime] (u : Window (2*m+1)), Increasing u →
    ∀ (A : Rep (PrimeClosure p) (SL (2*m+1) (PrimeClosure p))),
    SimpleHighestWeight A (Weight.inverseDotZero m p u) →
    RationalCohomology.IsPolynomialRepresentation A →
    Restricted (p:=p) (Weight.inverseDotZero m p u) →
    Regular (p:=p) (Weight.inverseDotZero m p u) →
    ∀ j, (4*(j+1)+1)*(2*m)<p →
      finiteDimension (restrictPrime _ p A) (j+1) = rationalDimension A j
  simplePSL : ∀ (p : ℕ) [Fact p.Prime], 3≤2*m+1 →
    IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin (2*m+1)) (ZMod p))
  finiteCohomology : ∀ (p : ℕ) [Fact p.Prime], FiniteComparison p

/-- One prime-field PSL module works in every requested positive degree up
to b. The cutoff depends only on m and b and is fixed before the prime. -/
theorem all_degrees (m : ℕ) (hm : 2≤m) (D : KLWindows m)
    (L : ParabolicLaws m D) (T : AlgebraicLaws m D L) (b : ℕ) :
    ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀<p →
    ∃ V : Rep (ZMod p) (PSL m p), AbsolutelyAdmissible V ∧ ∀ d : ℕ, 0<d → d≤b →
      finiteDimension V d =
        normalizeCoeff (D.polynomial D.longest (Weight.annularColumn m hm))
          ((D.coxLength (Weight.annularColumn m hm):ℤ)-D.coxLength D.longest) d := by
  refine ⟨max (max T.characterCutoff (2*m+1)) ((4*b+1)*(2*m)),?_⟩
  intro p inst hp
  have char : T.characterCutoff < p := by omega
  have rank : 2*m+1<p := by omega
  let w := nearWeight m p hm
  let u := Weight.uWindow m hm
  have eqn : Weight.inverseDotZero m p u=w.val := funext (Weight.actual_weight m p hm)
  have res : Restricted (p:=p) w.val := near_restricted _ _ hm rank
  have reg : Regular (p:=p) w.val := near_regular _ _ hm rank
  obtain ⟨A,hA,poly⟩ := T.highest p w res
  obtain ⟨B,dim,abs,ne,⟨form⟩⟩ := T.primeForm p w A hA poly res (near_nonzero _ _ hm)
  letI := T.simplePSL p (by omega)
  obtain ⟨V,hV,inflate⟩ := descend _ p (by omega) w A hA B dim abs ne form (T.finiteCohomology p)
  refine ⟨V,hV,?_⟩
  intro d pos bound
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  have primeBound : (4*(j+1)+1)*(2*m)<p :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : 4*(j+1)+1≤4*b+1)) (by omega)
  have hu : Increasing u := increasing m hm
  have hw : SimpleHighestWeight A (Weight.inverseDotZero m p u) := eqn ▸ hA
  have red : Restricted (p:=p) (Weight.inverseDotZero m p u) := eqn ▸ res
  have rg : Regular (p:=p) (Weight.inverseDotZero m p u) := eqn ▸ reg
  rw [inflate,T.bnp p u hu A hw poly red rg j primeBound,
    T.andersen p char u hu A hw poly red, ordinary_eq_parabolic _ _ _ u hu]
  simp only [u,reverse_u]

end MuThree.Application
