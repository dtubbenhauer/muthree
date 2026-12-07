import Applications.FlagOriginal
import MuThree.SmallWebs

/-! Theorem 1C.1. The cut and its two full-flag permutations are chosen
once. Its geometrical comparisons and residue projectives are allowed to
change with p. The strict order, the ordinary IC torsion, and the values
of the complete Laurent coefficients are all derived. -/
noncomputable section
namespace MuThree.Application.FlagOriginal
open FlagRoute FlagMultiplicity FlagKwon FlagLongest PermutationRank MuThree.FlagLabels
open MuThree.SmallWebs

/-- The three physical kinds of webs W(n). Each sign records the first
leg of one actual adjacent pair, in the cyclic order at the chosen cut. -/
inductive Boundary (bs : List Bool) : ℕ → Prop where
  | flower (legs : 2*bs.length=flower.b) : Boundary bs 2
  | theta (legs : 2*bs.length=theta.b) : Boundary bs 3
  | binary {n : ℕ} (hn : 4≤n) (a : MuThree.BinaryGeometry.Assignment (BinaryRail.wordFor n))
      (legs : 2*bs.length=MuThree.BinaryGeometry.numLegs a.stars) : Boundary bs n

theorem boundary_size {bs : List Bool} {n : ℕ} (B : Boundary bs n) :
    2≤bs.length ∧ (n=2 → dimension (normalize bs)=9) ∧
    (n=3 → dimension (normalize bs)=13) ∧ (4≤n → dimension (normalize bs)≤12*((n-2).log2+1)-2) := by
  cases B with
  | flower legs =>
    change 2*bs.length=12 at legs
    rw [normalized_dimension]
    omega
  | theta legs =>
    change 2*bs.length=18 at legs
    rw [normalized_dimension]
    omega
  | binary hn a legs =>
    have cnt := MuThree.BinaryGeometry.leg_count a
    have many : 2≤bs.length := by omega
    refine ⟨many,by omega,by omega,fun _=>binary_dimension_bound _ hn a bs ?_⟩
    exact (total_weights bs).1.trans legs

/-- The full-flag KL model for all primes in one fixed ordinary integral
Schubert family. The ordinary IC local groups have no p parameter. -/
structure Schubert (D : ℕ) (H : James.Coordinates D) where
  IC : FlagICTorsion.IntegralGroups D
  coordinates (p : ℕ) (hp : p.Prime) : Coordinates D p H
  support (p : ℕ) (hp : p.Prime) : Support (coordinates p hp).full
  parity (p : ℕ) (hp : p.Prime) : letI : Fact p.Prime := ⟨hp⟩
    IntegralIC (p:=p) (coordinates p hp).full IC

variable {I : Type} [DecidableEq I] {n r D : ℕ} {H : ∀D,James.Coordinates D}

/-- A single fixed cut carries the raw matching and web tableaux and the
two-flag maxima. Each prime separately supplies the usual module/sheaf
realizations of precisely these two generic supports. -/
structure AlignedCut (n : ℕ) (H : ∀D,James.Coordinates D) where
  signs : List Bool
  boundary : Boundary signs n
  D : ℕ
  size : D=dimension (normalize signs)
  X : Fixed (normalize signs).length D
  lowerFlow : X.lowerTable.cols=signedColumns (normalize signs).length (signAt (normalize signs))
  labels : Type
  [dec : DecidableEq labels]
  V : OrdinaryWeb labels n
  full : Schubert D (H D)
  comparison (p : ℕ) (hp : p.Prime) : letI : Fact p.Prime:=⟨hp⟩
    AtPrime X V (full.coordinates p hp)
attribute [instance] AlignedCut.dec

theorem specialized {p n : ℕ} (F : Laurent) (h : F=if p∣n then one else 0) :
    weight F=if p∣n then 1 else 0 := by
  split_ifs at h ⊢ with dvd
  · rw [h]; exact Finsupp.sum_single_index rfl
  · simp [h,weight]

/-- Actual aligned permutations with the strict northwest-rank Bruhat
comparison, both decreasing-subsequence bounds and the *graded* ordinary
KL coordinate at all primes. For a divisor there is a nonzero element
annihilated by p in the stalk/costalk of the same ordinary integral IC. -/
theorem main (R : Schensted) (P : AlignedCut n H) (hn : 2≤n) :
    P.X.lower.w=Layered.triples P.D ∧ Strict P.X.lower.w P.X.upper.w ∧
    LongestDecreasingBound (word P.X.lower.w) 3 ∧ LongestDecreasingBound (word P.X.upper.w) 3 ∧
    (∀p (hp : p.Prime),(P.full.coordinates p hp).polynomial P.X.lower.w P.X.upper.w=if p∣n then one else 0) ∧
    (∀p, p.Prime → p∣n → ∃y s k,FlagICTorsion.torsion p (P.full.IC P.X.upper.w y s k)) := by
  have nz : n≠0 := by omega
  have poly (p : ℕ) (hp : p.Prime) := by
    letI : Fact p.Prime:=⟨hp⟩
    exact coefficient (P.full.coordinates p hp) (P.comparison p hp) nz
  have occurs (p : ℕ) (hp : p.Prime) (h : p∣n) :
      FlagTransfer.coeff (P.full.coordinates p hp).full.chars P.X.upper.w P.X.lower.w 0=1 := by
    rw [←(P.full.coordinates p hp).stalkCoefficient,poly,if_pos h]
    exact Finsupp.single_eq_same
  have prime := Nat.minFac_prime (by omega : n≠1)
  letI : Fact n.minFac.Prime:=⟨prime⟩
  have diff := different (P.comparison n.minFac prime)
  have lt:=strict _ (P.full.support _ prime) _ _ diff (by rw [occurs _ prime (Nat.minFac_dvd n)]; decide)
  obtain ⟨lower,upper⟩:=avoiding R P.X
  refine ⟨aligned_lower R P.X P.signs (boundary_size P.boundary).1 rfl P.size P.lowerFlow,lt,lower,upper,poly,?_⟩
  intro p hp dvd
  letI : Fact p.Prime:=⟨hp⟩
  exact torsion (P.full.parity p hp) _ _ diff (by rw [occurs p hp dvd];decide)

/-- The specialization used inside §4G and the Schur-algebra comparison:
the same upper is retained for every prime. -/
def layered (R : Schensted) (P : AlignedCut n H) (hn : 2≤n) : Layered.Aligned H n := by
  obtain ⟨low,lt,_,_,poly,_⟩:=main R P hn
  obtain ⟨_,two,three,bound⟩:=boundary_size P.boundary
  refine ⟨P.D,P.X.upper.w,low ▸ lt,fun h=>P.size.trans (two h),fun h=>P.size.trans (three h),
    fun h=>P.size ▸ bound h,?_⟩
  intro p hp
  rw [←low,(P.full.coordinates p hp).evaluate]
  exact specialized _ (poly p hp)

end MuThree.Application.FlagOriginal
