import Applications.ProjectiveLabels

/-! Ingredients of §4C, Lemma 4C.2. Degree shifts are forgotten only for
testing membership of a simple head in a quotient. All stalk totals and
decomposition multiplicities below are nonnegative integers. -/
noncomputable section
namespace MuThree.Application.Labels

variable {R : Type} [Ring R]

/-- Homogeneous submodules are closed under all degree projections.
The module is considered over the generic fibre algebra, with its
ordinary integer grading. -/
def Graded {P : ModuleCat R} (part : ℤ → P → P) (N : Submodule R P) :=
  ∀ z∈N, ∀ d, part d z∈N

/-- The kernel of a graded projective cover of a graded simple is its
unique maximal graded submodule. An ungraded KLR projective need not
be local. -/
structure Cover (P S : ModuleCat R) where
  head : P →ₗ[R] S
  onto : Function.Surjective head
  simple : Nontrivial S
  part : ℤ → P → P
  maximal : ∀ N : Submodule R P, Graded part N → N≠⊤ → N ≤ LinearMap.ker head

def idealAction (J : Set R) (P : ModuleCat R) : Submodule R P :=
  Submodule.span R {x | ∃ j∈J, ∃ v : P, j • v=x}

/-- Tensoring the projective through the quotient leaves P/JP. It is
nonzero exactly when the simple head can be inflated from that quotient. -/
theorem head_test {P S : ModuleCat R} (C : Cover P S) (J : Set R)
    (homogeneous : Graded C.part (idealAction J P)) :
    idealAction J P≠⊤ ↔ Killed J S := by
  letI := C.simple
  constructor
  · intro live j hj s
    obtain ⟨v,rfl⟩ := C.onto s
    rw [←map_smul]
    exact C.maximal _ homogeneous live (Submodule.subset_span ⟨j,hj,v,rfl⟩)
  · intro killed eqn
    have incl : idealAction J P ≤ LinearMap.ker C.head := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,v,rfl⟩
      exact (C.head.map_smul j v).trans (killed j hj _)
    rw [eqn] at incl
    obtain ⟨s,hs⟩ := exists_ne (0:S)
    obtain ⟨v,rfl⟩ := C.onto s
    exact hs (incl (Submodule.mem_top : v∈(⊤ : Submodule R P)))

variable {ι : Type} [Fintype ι] [PartialOrder ι]

/-- The total stalk ranks of the characteristic-zero orbit complexes and
the generic fibre of the lifted modular complexes. rankOne records the
normalization at the open stratum; support is orbit closure. Additivity
of the stalk rank gives decompose. These are geometric data before any
cyclotomic quotient is taken. -/
structure StalkDecomposition (ι : Type) [Fintype ι] [PartialOrder ι] where
  genericRank : ι → ι → ℕ
  liftedRank : ι → ι → ℕ
  multiplicity : ι → ι → ℕ
  rankOne (i : ι) : genericRank i i=1 ∧ liftedRank i i=1
  supported (i j : ι) (outside : ¬ (j ≤ i)) : genericRank i j=0 ∧ liftedRank i j=0
  decompose (i j : ι) : liftedRank i j=∑ k, multiplicity i k*genericRank k j

theorem multiplicity_support (S : StalkDecomposition ι) (i j : ι) (outside : ¬ (j ≤ i)) :
    S.multiplicity i j=0 := by
  classical
  have le := Finset.single_le_sum (f:=fun k=>S.multiplicity i k*S.genericRank k j)
    (fun k _ => Nat.zero_le _) (Finset.mem_univ j)
  dsimp only at le
  rw [←S.decompose,(S.rankOne j).1,(S.supported i j outside).2,mul_one] at le
  exact Nat.eq_zero_of_le_zero le

theorem diagonal_one (S : StalkDecomposition ι) (i : ι) : S.multiplicity i i=1 := by
  classical
  have total := S.decompose i i
  rw [Finset.sum_eq_single i,(S.rankOne i).1,(S.rankOne i).2,mul_one] at total
  · exact total.symm
  · intro j _ ne
    by_cases under : j ≤ i
    · rw [(S.supported j i (fun h => ne (le_antisymm under h))).1,mul_zero]
    · rw [multiplicity_support S i j under,zero_mul]
  · simp

/-- Williamson Lemma 2.1 identifies transposed projective and simple
decomposition multiplicities. Realize each nonzero simple multiplicity
by its lattice, residue module, and simple subquotient. Both counts of
cyclotomic labels come from the same highest-weight multiplicity. -/
structure ModularComparison (ι : Type) [Fintype ι] [PartialOrder ι] (R : Type) [Ring R] where
  generic : ι → ModuleCat R
  modular : ι → ModuleCat R
  stalks : StalkDecomposition ι
  simpleFactors : ι → ι → ℕ
  brauer (i j : ι) : simpleFactors i j=stalks.multiplicity j i
  latticeFactor (i j : ι) (positive : 0<simpleFactors i j) : Constituent (generic i) (modular j)
  labels (J : Set R) (fieldIsGeneric : Bool) : Finset ι
  factors (J : Set R) (i : ι) (g : Bool) :
    i∈labels J g ↔ Killed J (if g then generic i else modular i)

/-- Equality of the two sets of *orbit* labels for a fixed cyclotomic
ideal. No equality of full decomposition matrices is required. -/
theorem invariant_labels (M : ModularComparison ι R) (J : Set R) (weightRank : ℕ)
    (genericCount : (M.labels J true).card=weightRank)
    (modularCount : (M.labels J false).card=weightRank) : M.labels J true=M.labels J false := by
  apply same_labels J M.generic M.modular _ _ (fun i=>by simpa using M.factors J i true)
    (fun i=>by simpa using M.factors J i false) _ (genericCount.trans modularCount.symm)
  intro i _
  apply M.latticeFactor
  rw [M.brauer,diagonal_one]
  decide

end MuThree.Application.Labels
