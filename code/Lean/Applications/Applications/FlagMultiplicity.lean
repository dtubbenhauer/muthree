import Mathlib.Data.Finsupp.Single
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic

/-! Modular projective multiplicities in 4D.1--2. Grades are actual integer
shifts. A coefficient equal to one at v=1 is upgraded to the constant Laurent
polynomial using symmetry and nonnegativity. A two-summand rational web fixes
the same upper label for all prime fibres and all cuts. -/
noncomputable section
namespace MuThree.Application.FlagMultiplicity
open scoped BigOperators

abbrev Laurent := ℤ →₀ ℕ
def one : Laurent := Finsupp.single 0 1
def weight (a : Laurent) := a.sum (fun _ k=>k)

theorem symmetric_one (a : Laurent) (symm : ∀j,a (-j)=a j) (sum : weight a=1) : a=one := by
  classical
  have hpos : a.support.Nonempty := by
    by_contra! h
    have empty : a.support=∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [weight,Finsupp.sum,empty] at sum
  obtain ⟨d,hd⟩ := hpos
  have nonzero : a d≠0 := Finsupp.mem_support_iff.mp hd
  have only {j : ℤ} (hj : j∈a.support) : j=d := by
    by_contra diff
    have lower : a d+a j ≤ ∑i∈a.support,a i := by
      have := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i=>a i)
        (s:={d,j}) (t:=a.support) (by simpa [Finset.insert_subset_iff] using And.intro hd hj)
        (by simp)
      simpa [Ne.symm diff] using this
    change ∑i∈a.support,a i=1 at sum
    have nj := Finsupp.mem_support_iff.mp hj
    omega
  have opposite : -d∈a.support := Finsupp.mem_support_iff.mpr (by rwa [symm])
  have zero : d=0 := by have := only opposite; omega
  subst d
  have supp : a.support={0} := by
    ext j
    rw [Finset.mem_singleton]
    constructor
    · exact only
    · rintro rfl
      exact hd
  change ∑i∈a.support,a i=1 at sum
  rw [supp,Finset.sum_singleton] at sum
  ext j
  change a j = (Finsupp.single 0 1 : Laurent) j
  rw [Finsupp.single_apply]
  by_cases hj : j=0
  · simpa [hj] using sum
  · have nz : j∉a.support := by simp [supp,hj]
    simp [Finsupp.notMem_support_iff.mp nz,Ne.symm hj]

variable {ι : Type} [DecidableEq ι]
def atom (i j : ι) (d : ℤ) : ℕ := if i=j ∧ d=0 then 1 else 0

/-- Rows are the rational-character decomposition of integral lifts of the
residue indecomposables. The rank-one local system fixes the unshifted
diagonal. Each graded row is thus distinguished by its own label. -/
structure Decomposition (ι : Type) where
  coeff : ι → ι → Laurent
  diagonal (b : ι) : coeff b b 0=1
  selfdual (b a : ι) (j : ℤ) : coeff b a (-j)=coeff b a j

/-- The coefficient for a fixed original upper and lower label. For bad
primes the module is indecomposable; for the others the normalized projector
splits off the lower web and leaves an indecomposable. Neither condition
specifies the label or shift of the complementary modular object. -/
theorem two_summands (D : Decomposition ι) (x w : ι) (different : x≠w) (divides : Prop) [Decidable divides]
    (lower : ∀a d,D.coeff x a d=atom x a d)
    (bad : divides → ∃i t, ∀a d, atom x a d+atom w a d=D.coeff i a (d-t))
    (good : ¬divides → ∃i t, ∀a d, atom x a d+atom w a d=atom x a d+D.coeff i a (d-t)) :
    D.coeff w x = if divides then one else 0 := by
  classical
  split_ifs with h
  · obtain ⟨i,t,H⟩ := bad h
    have self := H i t
    rw [sub_self,D.diagonal] at self
    have either : (i=x ∨ i=w) ∧ t=0 := by
      by_cases a : x=i <;> by_cases b : w=i <;> by_cases c : t=0 <;>
        simp_all [atom]
    obtain ⟨a|a,rfl⟩ := either
    · subst i
      have contradiction := H w 0
      simp [atom,lower,different] at contradiction
    · subst i
      ext d
      have eqn := H x d
      change (D.coeff w x) d=(Finsupp.single 0 1 : Laurent) d
      rw [Finsupp.single_apply]
      by_cases z : d=0 <;> simpa [atom,z,eq_comm,different,different.symm] using eqn.symm
  · obtain ⟨i,t,H⟩ := good h
    have single (a d) : atom w a d=D.coeff i a (d-t) := Nat.add_left_cancel (H a d)
    have diag := single i t
    rw [sub_self,D.diagonal] at diag
    have eqn : w=i ∧ t=0 := by simpa [atom] using diag
    obtain ⟨rfl,rfl⟩ := eqn
    ext j
    simpa [atom,different.symm] using (single x j).symm

omit [DecidableEq ι] in
/-- A generic matching occurs once in an arbitrary web. If its own residue
projective fails to split off, exactly one other normalized self-dual parity
row contributes, and its whole Laurent coefficient at the lower label is one. -/
theorem missing_matching (D : Decomposition ι) (x : ι) {τ : Type} [Fintype τ]
    (labels : τ → ι) (copies : τ → ℕ) (noMatching : ∀t,copies t>0 → labels t≠x)
    (genericOne : (∑t,copies t * weight (D.coeff (labels t) x))=1) :
    ∃ t, copies t=1 ∧ labels t≠x ∧ D.coeff (labels t) x=one := by
  classical
  have present : ∃t,copies t * weight (D.coeff (labels t) x)≠0 := by
    by_contra! zero
    simp [zero] at genericOne
  obtain ⟨t,positive⟩ := present
  have bound := Finset.single_le_sum (f:=fun i => copies i*weight (D.coeff (labels i) x))
    (fun i _ => Nat.zero_le _) (Finset.mem_univ t)
  rw [genericOne] at bound
  change copies t * weight (D.coeff (labels t) x)≤1 at bound
  have oneProduct : copies t * weight (D.coeff (labels t) x)=1 := by omega
  have unit : copies t=1 := Nat.eq_one_of_dvd_one ⟨_,oneProduct.symm⟩
  have count : weight (D.coeff (labels t) x)=1 := by simpa [unit] using oneProduct
  exact ⟨t,unit,noMatching t (by omega),symmetric_one _ (D.selfdual (labels t) x) count⟩

end MuThree.Application.FlagMultiplicity
