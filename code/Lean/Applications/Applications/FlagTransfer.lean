import Applications.FlagMultiplicity
import Applications.PermutationRank
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.Tactic

/-! Transfer of graded parity-to-IC coefficients in §4D. Both characteristic
zero objects and integral extensions are pushed through actual functors.
For an open restriction some simple objects are annihilated; the two surviving
labels must map injectively. The statement includes the integer grading. -/
noncomputable section
namespace MuThree.Application.FlagTransfer
open CategoryTheory Limits

variable (I C K : Type) [DecidableEq I] [Category.{0} C] [Category.{0} K] [Preadditive K] [HasFiniteBiproducts K]
/-- The split character in the category of generic direct sums of shifts of
simple IC sheaves. Its coordinates are the multiplicities on actual direct
sums. The complete-DVR parity lift is not assumed simple after base change. -/
structure Characters where
  parity : I → C
  generic : C ⥤ K
  IC : I → ℤ → K
  count : K → I → ℤ → ℕ
  iso (A B : K) (f : A ≅ B) : count A=count B
  zero (A : K) (h : IsZero A) (i t) : count A i t=0
  sum (N : ℕ) (a : Fin N → K) (i t) : count (⨁a) i t=∑j,count (a j) i t
  basis (j i : I) (k t : ℤ) : count (IC j k) i t=if j=i ∧ k=t then 1 else 0
  split (w : I) : ∃ N : ℕ, ∃label : Fin N→I, ∃shift : Fin N→ℤ,
    Nonempty (generic.obj (parity w) ≅ ⨁fun j=>IC (label j) (shift j))

variable {I J C K D L : Type} [DecidableEq I] [DecidableEq J]
  [Category.{0} C] [Category.{0} K] [Preadditive K] [HasFiniteBiproducts K]
  [Category.{0} D] [Category.{0} L] [Preadditive L] [HasFiniteBiproducts L]
  (A : Characters I C K) (B : Characters J D L)

def coeff (w x : I) (j : ℤ) : ℕ := A.count (A.generic.obj (A.parity w)) x j

/-- The functor on the two coefficient systems, compatibility of base change,
and its action on individual normalized simple objects. The map on labels is
only partially defined (open restriction). It must be injective on surviving
labels. No numerical assertion on either expansion is part of the interface.
The integral image identification is a consequence of the JMW normalization
on surviving open strata or of indecomposability under flag pullback. -/
structure Transport where
  integral : C ⥤ D
  generic : K ⥤ L
  [additive : generic.Additive]
  square : integral ⋙ B.generic ≅ A.generic ⋙ generic
  label : I → Option J
  injective (i j : I) (b : J) : label i=some b → label j=some b → i=j
  keep (i : I) (j : J) (h : label i=some j) : Nonempty (integral.obj (A.parity i) ≅ B.parity j)
  keepIC (i : I) (j : J) (h : label i=some j) (d : ℤ) : Nonempty (generic.obj (A.IC i d) ≅ B.IC j d)
  killIC (i : I) (h : label i=none) (d : ℤ) : IsZero (generic.obj (A.IC i d))

attribute [instance] Transport.additive

/-- Each surviving graded coefficient is unchanged. Applied to restriction,
frame-bundle descent, two normalized flag refinements and fixing the first
full flag, this gives the coefficient in the full-flag ordinary KL basis. -/
theorem graded (P : Transport A B) (w x : I) (v y : J) (ww : P.label w=some v)
    (xx : P.label x=some y) (t : ℤ) : coeff A w x t=coeff B v y t := by
  obtain ⟨N,label,shift,⟨e⟩⟩ := A.split w
  obtain ⟨kept⟩ := P.keep w v ww
  let sum := fun a : Fin N => A.IC (label a) (shift a)
  let f := ((B.generic.mapIso kept).symm ≪≫ P.square.app (A.parity w)) ≪≫
    (P.generic.mapIso e ≪≫ P.generic.mapBiproduct sum)
  unfold coeff
  rw [A.iso _ _ e,B.iso _ _ f,A.sum,B.sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [A.basis]
  have image : (P.generic.obj ∘ sum) a=P.generic.obj (A.IC (label a) (shift a)) := rfl
  rw [image]
  cases h : P.label (label a) with
  | none =>
    have ne : label a≠x := by intro eq; rw [eq,xx] at h; contradiction
    rw [B.zero _ (P.killIC _ h _)]; simp [ne]
  | some z =>
    obtain ⟨iso⟩ := P.keepIC _ _ h (shift a)
    rw [B.iso _ _ iso,B.basis]
    have same : label a=x ↔ z=y := by
      constructor
      · intro eq; subst x; exact Option.some.inj (h.symm.trans xx)
      · intro eq; subst z; exact P.injective _ _ _ h xx
    simp only [same]

/-- The support of the parity extension is the Schubert closure labelled
by w. On the open stratum of a generic summand X_x its rank-one stalk
forces that stratum into the support. The rank criterion is the
northwest-rank Bruhat order on actual symmetric-group permutations. -/
theorem strict_of_occurrence {d : ℕ} {x w : PermutationRank.Perm d}
    (A : Characters (PermutationRank.Perm d) C K) (different : x≠w)
    (stalk : K → PermutationRank.Perm d → ℕ)
    (invariant : ∀Y Z : K,Nonempty (Y ≅ Z) → stalk Y=stalk Z)
    (add : ∀ (N : ℕ) (Y : Fin N → K) (s),stalk (⨁Y) s=∑i,stalk (Y i) s)
    (diagonal : ∀(i : PermutationRank.Perm d) (t : ℤ), 0<stalk (A.IC i t) i)
    (closure : ∀s,¬PermutationRank.Bruhat s w → stalk (A.generic.obj (A.parity w)) s=0)
    {t : ℤ} (occurs : 0<coeff A w x t) : PermutationRank.Strict x w := by
  refine ⟨?_,different⟩
  by_contra outside
  obtain ⟨N,label,k,⟨e⟩⟩ := A.split w
  have zero := closure x outside
  rw [invariant _ _ ⟨e⟩,add] at zero
  unfold coeff at occurs
  rw [A.iso _ _ e,A.sum] at occurs
  have pos := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt occurs)
  obtain ⟨i,_,ipos⟩ := pos
  rw [A.basis] at ipos
  have same : label i=x ∧ k i=t := by
    by_contra no; simp [no] at ipos
  have nz := diagonal (label i) (k i)
  have le := Finset.single_le_sum (f:=fun a => stalk (A.IC (label a) (k a)) x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [zero] at le
  have no : stalk (A.IC (label i) (k i)) x=0 := Nat.eq_zero_of_le_zero le
  rw [←same.1] at no
  omega

end MuThree.Application.FlagTransfer
