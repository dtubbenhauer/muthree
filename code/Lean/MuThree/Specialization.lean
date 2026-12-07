import Std

/-! The c-adic argument in Lemma 5A.1, for a module with polynomial
coordinates. A finite graded-free foam algebra has such coordinates by
the universal circle/digon/square decomposition. -/
namespace MuThree.Specialization

/-- In coordinates in a free module, membership in the k-th power of the
parameter ideal means all coefficients strictly below k vanish. -/
def divisible [Zero R] (coord : A → I → Nat → R) (k : Nat) (a : A) : Prop :=
  ∀ i d, d<k → coord a i d = 0

theorem zero_if_all_powers [Zero R] (coord : A → I → Nat → R) (z : A)
    (detect : ∀ a, (∀ i d, coord a i d=0) → a=z)
    (a : A) (h : ∀ k, divisible coord k a) : a=z :=
  detect a (fun i d => h (d+1) i d (by omega))

/-- Applies to polynomial structure constants depending on c as well as
constant matrices. Only multiplication of powers of the central parameter
and detection of zero by free coordinates are used. -/
theorem idempotent_survives [Zero R] (coord : A → I → Nat → R)
    (z : A) (mul : A → A → A) (detect : ∀ a, (∀ i d, coord a i d=0) → a=z)
    (product : ∀ a b n m, divisible coord n a → divisible coord m b →
      divisible coord (n+m) (mul a b)) (e : A) (idem : mul e e=e)
    (nonzero : e≠z) : ¬ (∀ i, coord e i 0=0) := by
  intro vanish
  apply nonzero
  apply zero_if_all_powers coord z detect
  intro k
  have once : divisible coord 1 e := by
    intro i d hd
    have : d=0 := by omega
    simpa [this] using vanish i
  induction k with
  | zero => intro i d hd; omega
  | succ k ih =>
    rw [←idem]
    exact product e e k 1 ih once

/-- A signed inclusion–exclusion sum for the ranks of all partial
retractions. The argument subtracts the contribution that also retracts
the next disk; with no remaining disks it reads the measured rank. -/
def rankDifference (rank : List Bool → Int) (done : List Bool) : Nat → Int
  | 0 => rank done.reverse
  | k+1 => rankDifference rank (false::done) k - rankDifference rank (true::done) k

def partialRank : List Int → List Bool → Int
  | [], _ => 1
  | d::ds, b::bs => (if b then 1 else d) * partialRank ds bs
  | _::_, [] => 1

theorem mixed_rank_exact (ds : List Int) (done : List Bool) (prefixRank : Int)
    (rank : List Bool → Int) (values : ∀ xs : List Bool, xs.length = ds.length →
      rank (done.reverse++xs) = prefixRank * partialRank ds xs) :
    rankDifference rank done ds.length =
      prefixRank * (ds.map (·-1)).foldr (·*·) 1 := by
  induction ds generalizing done prefixRank with
  | nil =>
    have h := values [] rfl
    simpa [rankDifference,partialRank] using h
  | cons d ds ih =>
    have child (b : Bool) := ih (b::done) (prefixRank*(if b then 1 else d)) (by
      intro xs hx
      have h := values (b::xs) (by simp [hx])
      simpa [partialRank,List.append_assoc,Int.mul_assoc] using h)
    simp only [List.length_cons,rankDifference,child false,child true,List.map_cons,List.foldr_cons]
    grind

end MuThree.Specialization
