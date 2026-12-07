import Applications.ParityLabels

/-! Rectangular specialization of the single-sink type A orbit
parametrization (Lemma 4C.2, manuscript lines 1453–1485). Index a root
by its one-based endpoints (i,j); its quiver interval is [i,j-1]. -/
noncomputable section
namespace MuThree.Application.Labels
variable {ι R H k : Type} [Ring R] [Ring H] [Field k]

structure Root (n : ℕ) where
  first : ℕ
  last : ℕ
  pos : 1 ≤ first
  ordered : first < last
  last_le : last ≤ n

/-- The actual finite rows of a highest-weight tableau. Shape is numbered
from zero for the row lookup; the alphabet is numbered from one. -/
structure Tableau (n : ℕ) (shape : ℕ → ℕ) where
  row : ℕ → List ℕ
  length (i : ℕ) : (row i).length=shape i
  entries (i x : ℕ) (mem : x∈row i) : 1 ≤ x ∧ x ≤ n
  weakly (i : ℕ) : (row i).Pairwise (· ≤ ·)
  strict (i j x y : ℕ) (h : (row i)[j]?=some x) (g : (row (i+1))[j]?=some y) : x<y

def rectangle (r d : ℕ) (t : ℕ) := if t<r then d else 0
def IsPartition (n : ℕ) (shape : ℕ → ℕ) :=
  (∀ i j, i ≤ j → shape j ≤ shape i) ∧ ∀ i, n ≤ i → shape i=0

theorem rectangular_partition (r d : ℕ) : IsPartition (2*r) (rectangle r d) := by
  constructor
  · intro i j h
    unfold rectangle
    split_ifs <;> omega
  · intro i h
    simp [rectangle,show ¬ i<r by omega]

def leftShape (shape : ℕ → ℕ) (r d t : ℕ) := if t<r then d-shape (r-1-t) else 0
def rightShape (shape : ℕ → ℕ) (r t : ℕ) := shape (r+t)

/-- The three blocks in Kwon (5.4)–(5.7). The left/right Lusztig
coefficients count entries in the indicated rows; the crossing block
comes from the matrix M of the tableau correspondence. The bounds on
auxiliary lengths are independent of the quiver orbit and the field. -/
structure Blocks (shape : ℕ → ℕ) (r d : ℕ) where
  left : ℕ → List ℕ
  right : ℕ → List ℕ
  cross : ℕ → ℕ → ℕ
  leftLength (t : ℕ) : (left t).length=leftShape shape r d t
  rightLength (t : ℕ) : (right t).length=rightShape shape r t

def Blocks.coordinate {n shape r d} (u : Blocks shape r d) (a : Root n) : ℕ :=
  if a.last ≤ r then (u.left (r-a.last)).count a.first
  else if r<a.first then (u.right (a.first-r-1)).count a.last
  else u.cross a.first a.last

theorem rectangle_blocks {n r d : ℕ} (u : Blocks (rectangle r d) r d) (a : Root n)
    (nz : 0<u.coordinate a) : a.first ≤ r ∧ r<a.last := by
  have emptyLeft (t : ℕ) : u.left t=[] := by
    apply List.eq_nil_of_length_eq_zero
    rw [u.leftLength]
    by_cases h : t<r
    · simp [leftShape,rectangle,h,show r-1-t<r by omega]
    · simp [leftShape,h]
  have emptyRight (t : ℕ) : u.right t=[] := by
    apply List.eq_nil_of_length_eq_zero
    rw [u.rightLength]
    simp [rightShape,rectangle]
  by_cases lo : a.last ≤ r
  · simp [Blocks.coordinate,lo,emptyLeft] at nz
  by_cases hi : r<a.first
  · simp [Blocks.coordinate,lo,hi,emptyRight] at nz
  omega

def Copies {n : ℕ} (datum : Root n → ℕ) := Σ a, Fin (datum a)
def copyInterval {n : ℕ} (datum : Root n → ℕ) (q : Copies datum) : Interval := ⟨q.1.first,q.1.last-1⟩

/-- Any fixed representative of a quiver orbit on spaces of dimension
beta may differ from the interval-coordinate model by a change of basis
at every quiver vertex. -/
structure OrbitRep (k : Type) [Field k] (r : ℕ) (beta : ℕ → ℕ) (datum : Root (2*r) → ℕ) where
  arrow (a b : ℕ) : (Fin (beta a) → k) →ₗ[k] (Fin (beta b) → k)
  vertex (a : ℕ) : (Fin (beta a) → k) ≃ₗ[k] (At (copyInterval datum) a → k)
  intertwines (a b : ℕ) (edge : toward r a b) (bounds : 1 ≤ a ∧ a<2*r ∧ 1 ≤ b ∧ b<2*r)
    (x : Fin (beta a) → k) :
    vertex b (arrow a b x)=arrowMap k (copyInterval datum) a b (vertex a x)

def InOpen {r beta datum} (o : OrbitRep k r beta datum) :=
  ∀ a b, toward r a b → (1 ≤ a ∧ a<2*r ∧ 1 ≤ b ∧ b<2*r) → Function.Injective (o.arrow a b)

theorem open_of_blocks {r d beta} {datum : Root (2*r) → ℕ} (o : OrbitRep k r beta datum)
    (T : Blocks (rectangle r d) r d) (coord : datum=T.coordinate) : InOpen o := by
  have crosses (i : Copies datum) : active (copyInterval datum i) r := by
    have pos : 0<datum i.1 := (Nat.zero_le i.2.val).trans_lt i.2.isLt
    have c := rectangle_blocks T i.1 ((congrFun coord i.1) ▸ pos)
    exact ⟨c.1,by change r ≤ i.1.last-1; omega⟩
  intro a b edge bounds x y eqn
  apply (o.vertex a).injective
  apply all_arrows_injective k (copyInterval datum) r crosses a b edge
  rw [←o.intertwines a b edge bounds,←o.intertwines a b edge bounds,eqn]

/-- The characteristic-zero dictionary on a fixed weight space: the
quotient on projectives categorifies the highest-weight projection;
Webster 8.5 and 1.15 identify its nonzero canonical basis terms.
Kwon Theorem 5.4 computes the three blocks, and Kato Theorem 4.3
identifies their entries with interval multiplicities of the orbit.
Both statements below range over highest-weight tableaux, prior to
specialization to a rectangle. -/
structure CanonicalDictionary (ι R H : Type) [Ring R] [Ring H] (r : ℕ) where
  genericMap : R →+* H
  projective : ι → ModuleCat H
  datum : ι → Root (2*r) → ℕ
  ideal : (ℕ → ℕ) → Set R
  highestIndex (shape : ℕ → ℕ) : Tableau (2*r) shape → (Root (2*r) → ℕ)
  irreps (shape : ℕ → ℕ) (t : Tableau (2*r) shape) : Prop
  quotient (shape : ℕ → ℕ) (partition : IsPartition (2*r) shape) (i : ι) :
    idealAction (genericMap '' ideal shape) (projective i)≠⊤ →
      ∃ t, irreps shape t ∧ datum i=highestIndex shape t
  kwon (interior : 1<r) (shape : ℕ → ℕ) (partition : IsPartition (2*r) shape)
    (d : ℕ) (fits : shape 0 ≤ d) (t : Tableau (2*r) shape)
    (weight : irreps shape t) : ∃ u : Blocks shape r d, highestIndex shape t=u.coordinate

/-- Forget the characteristic-zero scalar action to the common integral
algebra R. This restriction is used only for stable-lattice comparisons.
Projective covers are taken over H. -/
structure ScalarRestriction (φ : R →+* H) (A : ModuleCat R) (B : ModuleCat H) where
  carrier : A ≃+ B
  act (j : R) (a : A) : carrier (j • a)=φ j • carrier a

theorem killed_after_restriction {φ : R →+* H} {A : ModuleCat R} {B : ModuleCat H}
    (F : ScalarRestriction φ A B) (J : Set R) (h : Killed J A) : Killed (φ '' J) B := by
  rintro _ ⟨j,hj,rfl⟩ x
  obtain ⟨a,rfl⟩ := F.carrier.surjective x
  rw [←F.act,h j hj a,map_zero]

/-- The projective-cover test, support and Brauer reciprocity provide
the orbit-label comparison at every splitting modular system. Only
general KLR/crystal, quiver classification, and weight dimensions are
supplied as literature inputs. The vanishing off the crossing rectangle
and all arrow injections are conclusions. -/
theorem rectangular_orbits [Fintype ι] [PartialOrder ι] (M : ModularComparison ι R)
    (r d : ℕ) (D : CanonicalDictionary ι R H r)
    (genericSimple : ι → ModuleCat H)
    (scalars : ∀i, ScalarRestriction D.genericMap (M.generic i) (genericSimple i))
    (heads : ∀i, Cover (D.projective i) (genericSimple i))
    (homogeneous : ∀i, Graded (heads i).part (idealAction (D.genericMap '' D.ideal (rectangle r d)) (D.projective i)))
    (beta : ℕ → ℕ)
    (orbits : ∀i, OrbitRep k r beta (D.datum i)) (dim : ℕ)
    (count0 : (M.labels (D.ideal (rectangle r d)) true).card=dim)
    (countp : (M.labels (D.ideal (rectangle r d)) false).card=dim) :
    M.labels (D.ideal (rectangle r d)) true=M.labels (D.ideal (rectangle r d)) false ∧
      ∀ i∈M.labels (D.ideal (rectangle r d)) false, InOpen (orbits i) := by
  have equality := invariant_labels M _ dim count0 countp
  refine ⟨equality,?_⟩
  intro i hi
  rw [←equality] at hi
  by_cases interior : 1<r
  swap
  · intro a b edge bounds
    rcases edge with h|h <;> omega
  have killed : Killed (D.ideal (rectangle r d)) (M.generic i) := by
    simpa using (M.factors _ i true).mp hi
  obtain ⟨t,weight,matchIndex⟩ := D.quotient _ (rectangular_partition r d) i ((head_test (heads i) _ (homogeneous i)).mpr (killed_after_restriction (scalars i) _ killed))
  obtain ⟨u,eqn⟩ := D.kwon interior _ (rectangular_partition r d) d (by simp [rectangle]; split <;> omega) t weight
  exact open_of_blocks (orbits i) u (matchIndex.trans eqn)

end MuThree.Application.Labels
