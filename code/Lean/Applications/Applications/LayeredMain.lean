import Applications.SchubertEuler
import Applications.LayeredPrimes

/-! Lemmas 4G.1 and 4G.2 in the actual finite symmetric groups. The
binary input below is the pair of 1C.1 / 4D.2 at an aligned cut; all
the passage to a *common* upper stratum and the counting are derived. -/
noncomputable section
namespace MuThree.Application.Layered
open PermutationRank

/-- Achar–Riche, Theorem 2.6 and §2.7, specialization at 1. The integral
IC upper argument is d(u), its simple constituent is d(v). The order of
these two arguments incorporates the transpose of the projective matrix. -/
def AcharRiche (I : ∀D,ICData D) (H : ∀D,James.Coordinates D) :=
  ∀ D (u v : Perm D) (p : ℕ), p.Prime →
    (I D).decomposition p (dual v) (dual u)=(H D).change p u v

/-- Values of the cut sizes and the two coefficient conclusions from the
earlier binary construction, before any embedding into the large flag. -/
structure Aligned (H : ∀D,James.Coordinates D) (n : ℕ) where
  D : ℕ
  w : Perm D
  lower : Strict (triples D) w
  smallTwo : n=2 → D=9
  smallThree : n=3 → D=13
  budget : 4≤n → D≤12*((n-2).log2+1)-2
  change (p : ℕ) (hp : p.Prime) : (H D).change p (triples D) w=if p∣n then 1 else 0

theorem fit {n k : ℕ} (H : ∀D,James.Coordinates D) (A : Aligned H n)
    (hk : 8≤k) (hn : 2≤n) (bound : n≤2^(k/4)+1) : A.D≤3*k := by
  by_cases h : n=2
  · rw [A.smallTwo h]; omega
  by_cases t : n=3
  · rw [A.smallThree t]; omega
  have big : 4≤n := by omega
  have bits : (n-2).log2<k/4 := (Nat.log2_lt (by omega)).mpr (by omega)
  have b := A.budget big
  omega

def stratum {n k : ℕ} {H : ∀D,James.Coordinates D} (A : Aligned H n) (fit : A.D≤3*k) :
    Perm (3*k) := pad k A.D fit (dual A.w)

theorem strict_stratum {n k : ℕ} {H : ∀D,James.Coordinates D} (A : Aligned H n) (f : A.D≤3*k) :
    Strict (stratum A f) (layered k) := by
  have h := dual_bruhat A.lower.1
  rw [←common_upper k A.D f]
  refine ⟨(pad_bruhat ..).mpr h,?_⟩
  intro eqn
  have u := pad_injective k A.D f eqn
  have w : A.w.symm=(triples A.D).symm := by
    apply Equiv.ext
    intro i
    have s := Equiv.congr_fun u (Fin.rev i)
    simpa [dual] using s
  exact A.lower.2 (by simpa using (congrArg Equiv.symm w).symm)

theorem layered_multiplicity {n k : ℕ} (I : ∀D,ICData D) (S : SliceLaws I)
    (H : ∀D,James.Coordinates D) (ar : AcharRiche I H) (A : Aligned H n) (f : A.D≤3*k) :
    Strict (stratum A f) (layered k) ∧ ∀p, p.Prime →
    (I (3*k)).decomposition p (stratum A f) (layered k)=if p∣n then 1 else 0 := by
  refine ⟨strict_stratum A f,?_⟩
  intro p hp
  rw [←common_upper k A.D f]
  exact (pad_decomposition I S k A.D f p hp _ _ (dual_bruhat A.lower.1)).trans
    ((ar _ _ _ _ hp).trans (A.change p hp))

/-- The explicit assignment is independent of p. Outside the range it is
extended by the identity only to obtain a total function on ℕ. -/
def allStrata (H : ∀D,James.Coordinates D) (A : ∀n,2≤n → Aligned H n) (k : ℕ) (hk : 8≤k) :
    ℕ → Perm (3*k) := fun n =>
  if h : 2≤n ∧ n≤2^(k/4)+1 then stratum (A n h.1) (fit H _ hk h.1 h.2) else 1

theorem common_family (I : ∀D,ICData D) (S : SliceLaws I) (H : ∀D,James.Coordinates D)
    (ar : AcharRiche I H) (A : ∀n,2≤n → Aligned H n) (k : ℕ) (hk : 8≤k) :
    ∀n, 2≤n → n≤2^(k/4)+1 →
    Strict (allStrata H A k hk n) (layered k) ∧ ∀p, p.Prime →
        (I (3*k)).decomposition p (allStrata H A k hk n) (layered k)=if p∣n then 1 else 0 := by
  intro n hn bound
  simpa only [allStrata,dif_pos (And.intro hn bound)] using
    layered_multiplicity I S H ar (A n hn) (fit H _ hk hn bound)

/-- The same common upper variety simultaneously realizes all the
multiplicity-one lower bounds and the absolute characteristic-cycle bound. -/
theorem common_components {Component : Type} [DecidableEq Component]
    (I : ∀D,ICData D) (S : SliceLaws I) (H : ∀D,James.Coordinates D)
    (ar : AcharRiche I H) (A : ∀n,2≤n → Aligned H n) (k : ℕ) (hk : 8≤k)
    (C : Cycles (Perm (3*k)) Component (fun p t=>(I (3*k)).decomposition p t (layered k))) :
    (∀p, p.Prime → p≤2^(k/4)+1 → ∃ P : Finset (Perm (3*k)),
      (2^(k/4)+1)/p≤10*P.card ∧ ∀x∈P,(I (3*k)).decomposition p x (layered k)=1) ∧
    ∃ P : Finset Component,(2:ℝ)^((k:ℝ)/4)≤40*P.card ∧ ∀ t∈P, 0<C.multiplicity t := by
  have h := common_family I S H ar A k hk
  let z := allStrata H A k hk
  let mult := fun p t => (I (3*k)).decomposition p t (layered k)
  have ind : ∀ n, 2≤n → n≤2^(k/4)+1 → ∀ q, q.Prime → mult q (z n)=if q∣n then 1 else 0 :=
    fun n hn hm => (h n hn hm).2
  exact ⟨fun p hp ok => distinct_constituents _ p hp ok z mult ind,
    many_components k hk z mult C ind⟩

end MuThree.Application.Layered
