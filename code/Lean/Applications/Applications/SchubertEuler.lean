import Applications.LayeredConvex

/-! Multiplicities of integral IC reduction can be recovered in a Bruhat
interval from Euler characteristics of stalks. The only comparison of local
singularities here is the uniform normal-slice isomorphism of Woo–Yong
(Theorem 4.2 and Lemma 2.1), over the complex flag varieties; IC sheaves
may have any coefficient field. The comparison never mentions reduction
multiplicities. -/
noncomputable section
namespace MuThree.Application.Layered
open PermutationRank
open scoped BigOperators

def interval {D} (a b : Perm D) : Finset (Perm D) := by
  classical exact Finset.univ.filter fun u => Bruhat a u ∧ Bruhat u b

@[simp] theorem mem_interval {D} {u a b : Perm D} :
    u∈interval a b ↔ Bruhat a u ∧ Bruhat u b := by classical simp [interval]

private theorem reflB {D} (x : Perm D) : Bruhat x x := fun _ _ => le_rfl
private theorem transB {D} {x y z : Perm D} (a : Bruhat x y) (b : Bruhat y z) :
    Bruhat x z := fun i j => (b i j).trans (a i j)

/-- The indexing data of a general Woo–Yong interval pattern embedding,
including a common pattern on the chosen positions, equality outside
them, and the length equality in their Lemma 2.1. -/
structure Pattern {D N} (a b : Perm D) (x y : Perm N) where
  indices : Fin D → Fin N
  increasing : StrictMono indices
  lowOrder (i j) : x (indices i)<x (indices j) ↔ a i<a j
  highOrder (i j) : y (indices i)<y (indices j) ↔ b i<b j
  outside (i : Fin N) (h : i∉Set.range indices) : x i=y i
  source : Bruhat a b
  target : Bruhat x y
  length : inversions y+inversions a=inversions b+inversions x

theorem actual_pattern (k D : ℕ) (f : D≤3*k) (a b : Perm D) (h : Bruhat a b) :
    Nonempty (Pattern a b (pad k D f a) (pad k D f b)) := by
  have ord (v : Perm D) (i j : Fin D) :
      pad k D f v (suffixPos f i)<pad k D f v (suffixPos f j) ↔ v i<v j := by
    change (pad k D f v (suffixPos f i)).val < (pad k D f v (suffixPos f j)).val ↔ _
    rw [tail_order,tail_order]; exact (unused_strict D).lt_iff_lt
  refine ⟨⟨suffixPos f,?_,ord a,ord b,?_,h,(pad_bruhat k D f a b).mpr h,?_⟩⟩
  · intro x y hxy; exact Nat.add_lt_add_left hxy _
  · intro i hi
    obtain ⟨t,rfl⟩ := (shuffle f).surjective i
    cases t with
    | inl q => rw [fixed_prefix,fixed_prefix]
    | inr q => exact (hi ⟨q,(shuffle_right f q).symm⟩).elim
  · rw [pad_length,pad_length]; omega

/-- Coefficients of the IC sheaf: 0 is rational and p is the residue
field in characteristic p. The Euler characteristic of its stalk in
the cell of a is multiplied by (-1)^length(a), so the diagonal is one.
The last equality is ordinary additivity on a composition series of the
derived reduction, evaluated on stalk cochains (AR16 §2.7). -/
structure ICData (D : ℕ) where
  euler : ℕ → Perm D → Perm D → ℤ
  decomposition : ℕ → Perm D → Perm D → ℕ
  diagonal (p : ℕ) (a : Perm D) : euler p a a=1
  series (p : ℕ) (prime : p.Prime) (a b : Perm D) (h : Bruhat a b) :
    euler 0 a b=∑ u ∈ interval a b,euler p a u * decomposition p u b

/-- Woo–Yong Lemmas 2.1, 3.2 and Theorem 4.2. A row/column deletion
identifies the normal slices. The affine factor has dimension length of
the lower cell; its perverse shift cancels the sign in the definition of
the row-normalized Euler characteristic for either choice of coefficients.
Bruhat grading by inversion number is the ordinary finite Coxeter result. -/
structure SliceLaws (I : ∀ D, ICData D) where
  graded {D} (x y : Perm D) (h : Strict x y) : inversions x < inversions y
  invariant {D N} (a b : Perm D) (x y : Perm N) (P : Pattern a b x y) (p : ℕ)
    (field : p=0 ∨ p.Prime) : (I D).euler p a b=(I N).euler p x y

private theorem interval_mapped (k D : ℕ) (f : D≤3*k) (a b : Perm D) :
    (interval a b).image (pad k D f)=interval (pad k D f a) (pad k D f b) := by
  classical
  ext w
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨lo,hi⟩ := mem_interval.mp hv
    exact mem_interval.mpr ⟨(pad_bruhat ..).mpr lo,(pad_bruhat ..).mpr hi⟩
  · intro h
    obtain ⟨lo,hi⟩ := mem_interval.mp h
    obtain ⟨v,hv,lo,hi⟩ := interval_image k D f a b w lo hi
    exact Finset.mem_image.mpr ⟨v,mem_interval.mpr ⟨lo,hi⟩,hv⟩

/-- Exact transport of Jordan–Hölder multiplicities, obtained by
triangular inversion on the computed common-prefix interval. -/
theorem pad_decomposition (I : ∀ D,ICData D) (S : SliceLaws I) (k D : ℕ)
    (f : D≤3*k) (p : ℕ) (hp : p.Prime) (a b : Perm D) (h : Bruhat a b) :
    (I (3*k)).decomposition p (pad k D f a) (pad k D f b)=(I D).decomposition p a b := by
  classical
  let P := pad k D f
  have euler (a b : Perm D) (h : Bruhat a b) (q : ℕ) (field : q=0 ∨ q.Prime) :
      (I D).euler q a b=(I (3*k)).euler q (P a) (P b) :=
    S.invariant _ _ _ _ (actual_pattern k D f a b h).some q field
  let distance := inversions b-inversions a
  induction dist : distance using Nat.strong_induction_on generalizing a with
  | h n ih =>
    have top := (I (3*k)).series p hp (P a) (P b) ((pad_bruhat ..).mpr h)
    have bot := (I D).series p hp a b h
    have head := euler a b h 0 (Or.inl rfl)
    have inA : a∈interval a b := mem_interval.mpr ⟨reflB _,h⟩
    rw [←interval_mapped,Finset.sum_image (by exact fun _ _ _ _ heq=>pad_injective k D f heq)] at top
    rw [←Finset.sum_erase_add _ _ inA] at top bot
    rw [(I D).diagonal,(I (3*k)).diagonal] at *
    have tail : ∀u∈(interval a b).erase a,
        (I (3*k)).euler p (P a) (P u) * (I (3*k)).decomposition p (P u) (P b) =
          (I D).euler p a u * (I D).decomposition p u b := by
      intro u hu
      obtain ⟨ne,hmem⟩ := Finset.mem_erase.mp hu
      obtain ⟨au,ub⟩ := mem_interval.mp hmem
      have smaller := S.graded a u ⟨au,Ne.symm ne⟩
      have upper : inversions u ≤ inversions b := by
        by_cases eqn : u=b
        · rw [eqn]
        · exact (S.graded u b ⟨ub,eqn⟩).le
      have eq := ih (inversions b-inversions u) (by dsimp [distance] at dist; omega) u ub rfl
      rw [←euler _ _ au p (Or.inr hp),eq]
    have sums := Finset.sum_congr rfl tail
    simp only [one_mul] at top bot
    dsimp only [P] at top bot head sums ⊢
    omega

end MuThree.Application.Layered
