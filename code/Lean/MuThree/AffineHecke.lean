import MuThree.AffineAveraging

namespace MuThree.Affine.Parabolic

/-! The comparison in §7B, at the level of the two ordinary Hecke bases.
All coefficients below are actual nonnegative integer Laurent coefficients.
The uniform hypotheses describe the two basis expansions of multiplication
by a finite parabolic symmetrizer. None refers to a charge, a degree cutoff,
or the coefficientwise inequality proved from them. -/
def sumBy (xs : List α) (f : α → Nat) : Nat :=
  match xs with
  | [] => 0
  | u::us => f u + sumBy us f

private theorem le_sum {xs : List α} {u : α} (h : u∈xs) (f : α→Nat) : f u ≤ sumBy xs f := by
  induction xs with
  | nil => simp at h
  | cons v vs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp [sumBy]
    · have := ih h; simp [sumBy]; omega

private theorem positive_member {xs : List α} {f : α→Nat} (h : 0<sumBy xs f) :
    ∃ u ∈ xs, 0<f u := by
  induction xs with
  | nil => simp [sumBy] at h
  | cons u us ih =>
    by_cases positive : 0<f u
    · exact ⟨u,by simp,positive⟩
    · simp only [sumBy] at h
      obtain ⟨v,hv,hpos⟩ := ih (by omega)
      exact ⟨v,List.mem_cons_of_mem _ hv,hpos⟩

def coeff (p : WeightedExponents) (i : Int) : Nat :=
  sumBy p fun t => if t.1=i then t.2 else 0

structure Term (W : Type) where
  index : W
  degree : Int
  multiplicity : Nat

/-- Finite standard and canonical coordinate laws for a finite Weyl
parabolic J inside a Coxeter group. The first argument of standard is the
canonical column, the second the standard row. An implementation must
identify these with ordinary normalized KL coordinates of the given system. -/
structure OrdinaryCoordinates (W G : Type) where
  bruhat : W → W → Prop
  refl : ∀ x, bruhat x x
  antisymm : ∀ {x y}, bruhat x y → bruhat y x → x=y
  trans : ∀ {x y z}, bruhat x y → bruhat y z → bruhat x z
  finite : List G
  index : G → W
  left : G → W → W
  inverseLeft : G → W → W
  right : W → G → W
  cancel : ∀ g w, inverseLeft g (left g w)=w
  uncancel : ∀ g w, left g (inverseLeft g w)=w
  longest : W
  maxLength : Nat
  length : G → Nat
  length_le : ∀ g ∈ finite, length g ≤ maxLength
  /-- Usual parabolic lifting of a Bruhat interval whose endpoint is
  maximal on its left parabolic coset (iterated simple lifting property). -/
  lift : ∀ t, (∀ g ∈ finite, bruhat (left g t) t) →
    ∀ g ∈ finite, ∀ x, bruhat x t → bruhat (left g x) t
  /-- EW positivity of standard and canonical structure constants is
  represented by their natural-number monomial multiplicities. -/
  standard : W → W → WeightedExponents
  product : W → List (Term W)
  /-- Ordinary Bruhat support, positivity and KL constant term one. -/
  supports : ∀ c y, 0<totalWeight (standard c y) ↔ bruhat y c
  strict : ∀ c y, y≠c → ∀ d≤0, coeff (standard c y) d=0
  /-- Bar invariance of the coefficients of the product of two self-dual
  canonical elements, expressed on positive support. -/
  bar : ∀ c t, t ∈ product c → 0<t.multiplicity →
    ∃ u ∈ product c, u.index=t.index ∧ u.degree= -t.degree ∧ 0<u.multiplicity
  /-- At v=1 the finite symmetrizer is the sum of all parabolic elements.
  Standard multiplication specializes to group multiplication. -/
  atOne : ∀ c y,
    sumBy (product c) (fun t => t.multiplicity * totalWeight (standard t.index y)) =
    sumBy finite (fun g => totalWeight (standard c (inverseLeft g y)))
  /-- In the standard basis the coefficient of H_longest in sym H_y is
  v^(-length y) for finite y and zero off the finite coset. -/
  symmetrizer : ∀ c d, sumBy (product c) (fun t => t.multiplicity * coeff (standard t.index longest) (d - t.degree)) =
    sumBy finite (fun g => coeff (standard c (index g)) (d + length g))
  /-- Right-invariant column on the finite coset, by the finite simple
  eigen-relations. This is the parabolic standard-coordinate ratio. -/
  ratio : ∀ c, (∀ g ∈ finite, bruhat (right c g) c) → ∀ g ∈ finite, ∀ z,
    coeff (standard c (index g)) z =
      coeff (standard c longest) (z - ((maxLength : Int) - length g))

def finitePoincare (D : OrdinaryCoordinates W G) : WeightedExponents :=
  D.finite.map fun g => ((D.maxLength : Int)-2*(D.length g : Int),1)

private theorem poincare_mass (D : OrdinaryCoordinates W G) : totalWeight (finitePoincare D) = D.finite.length := by
  unfold finitePoincare
  generalize D.finite = xs
  induction xs with
  | nil => rfl
  | cons g gs ih => simp [totalWeight,ih,Nat.add_comm]

private theorem projection (D : OrdinaryCoordinates W G) (c : W)
    (rightMax : ∀ g ∈ D.finite, D.bruhat (D.right c g) c) (z : Int) :
    sumBy (D.product c) (fun t => t.multiplicity * coeff (D.standard t.index D.longest) (z-t.degree)) =
      convolution (coeff (D.standard c D.longest)) z (finitePoincare D) := by
  rw [D.symmetrizer]; unfold finitePoincare
  have aux (xs : List G) (inside : ∀ g ∈ xs, g ∈ D.finite) :
      sumBy xs (fun g => coeff (D.standard c (D.index g)) (z + D.length g)) =
        convolution (coeff (D.standard c D.longest)) z (xs.map fun g => ((D.maxLength:Int)-2*(D.length g:Int),1)) := by
    induction xs with
    | nil => rfl
    | cons g gs ih =>
      have hs := D.ratio c rightMax g (inside g (by simp)) (z + D.length g)
      have ht := ih (fun g hg => inside _ (List.mem_cons_of_mem _ hg))
      simp [sumBy,convolution,ht,hs,show z + D.length g - (D.maxLength - (D.length g:Int)) = z - (D.maxLength - 2*(D.length g:Int)) by omega]
  exact aux D.finite (fun _ h => h)

/-- The leading double-coset canonical basis element occurs with a
nonpositive exponent in sym C_c. Its occurrence is derived at v=1, using
triangularity, Bruhat lifting, right maximality, and the double-coset witness. -/
theorem top_occurs (D : OrdinaryCoordinates W G) {c top : W}
    (rightMax : ∀ g ∈ D.finite, D.bruhat (D.right c g) c)
    (leftMax : ∀ g ∈ D.finite, D.bruhat (D.left g top) top)
    (ct : D.bruhat c top)
    (sameCoset : ∃ x ∈ D.finite, ∃ y ∈ D.finite, top = D.left x (D.right c y)) :
    ∃ t ∈ D.product c, t.index=top ∧ t.degree≤0 ∧ 0<t.multiplicity := by
  obtain ⟨x,hx,y,hy,hxy⟩ := sameCoset
  have atTop : 0<sumBy (D.product c) (fun t => t.multiplicity * totalWeight (D.standard t.index top)) := by
    rw [D.atOne]
    have good := (D.supports c (D.right c y)).mpr (rightMax y hy)
    have hit := le_sum hx (fun g => totalWeight (D.standard c (D.inverseLeft g top)))
    rw [hxy,D.cancel] at hit
    rw [hxy]
    omega
  obtain ⟨t,ht,hcoef⟩ := positive_member atTop
  have tm : 0<t.multiplicity := by
    by_cases z : t.multiplicity=0 <;> simp_all <;> omega
  have above : D.bruhat top t.index := (D.supports _ _).mp (by
    by_cases z : totalWeight (D.standard t.index top)=0 <;> simp_all <;> omega)
  have diagonal := (D.supports t.index t.index).mpr (D.refl _)
  have active : 0 < t.multiplicity * totalWeight (D.standard t.index t.index) := Nat.mul_pos tm diagonal
  have hit := le_sum ht (fun u => u.multiplicity * totalWeight (D.standard u.index t.index))
  rw [D.atOne] at hit
  obtain ⟨g,hg,hh⟩ := positive_member (Nat.lt_of_lt_of_le active hit)
  have below := D.lift top leftMax g hg _ (D.trans ((D.supports c _).mp hh) ct)
  rw [D.uncancel] at below
  have eq := D.antisymm below above
  by_cases nonpos : t.degree≤0
  · exact ⟨t,ht,eq,nonpos,tm⟩
  · obtain ⟨u,hu,idx,deg,pos⟩ := D.bar c t ht tm
    exact ⟨u,hu,idx.trans eq,by omega,pos⟩

/-- Ordinary coefficient comparison and extraction, for any spherical column
with an independently supplied coefficient at 2j. There is no assumption
giving a coefficientwise lower bound for the non-maximal column. -/
theorem ordinary_average (D : OrdinaryCoordinates W G) {c top : W}
    (rightMax : ∀ g ∈ D.finite, D.bruhat (D.right c g) c)
    (leftMax : ∀ g ∈ D.finite, D.bruhat (D.left g top) top)
    (ct : D.bruhat c top) (strict : D.longest≠c)
    (sameCoset : ∃ x ∈ D.finite, ∃ y ∈ D.finite, top = D.left x (D.right c y))
    {j A : Nat} (pos : 0<A) (spherical : A≤coeff (D.standard top D.longest) (2*(j:Int))) :
    ∃ d : Int, 1≤d ∧ d≤2*(j:Int)+D.maxLength ∧ A≤D.finite.length*coeff (D.standard c D.longest) d := by
  obtain ⟨t,ht,idx,deg,mass⟩ := top_occurs D rightMax leftMax ct sameCoset
  let z := 2*(j:Int)+t.degree
  have one : z-t.degree=2*(j:Int) := by dsimp [z]; omega
  have h := le_sum ht (fun u => u.multiplicity * coeff (D.standard u.index D.longest) (z-u.degree))
  rw [projection D c rightMax,idx,one] at h
  have bound := Nat.le_trans spherical (Nat.le_trans
    (Nat.le_mul_of_pos_left _ mass) h)
  have support (u : Int × Nat) (hu : u ∈ finitePoincare D) : -(D.maxLength:Int)≤u.1 := by
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hu
    have := D.length_le g hg
    dsimp
    omega
  simpa [poincare_mass] using extract_degree (coeff (D.standard c D.longest)) (finitePoincare D)
    j D.maxLength A t.degree deg pos (D.strict c D.longest strict) support bound

end MuThree.Affine.Parabolic
