import Applications.PackingTrace
import Applications.FlowerFiber
import Mathlib.Algebra.Polynomial.Coeff

/-! §5A, lines 2151–2203. In the six-arc endomorphism group the six
circle factors each have a basis with zero, one or two dots. The universal
parameter c has degree six. Specialization is injective on homogeneous
degree zero. This lets the one-flower integral calculation normalize
the local cup and cap in every exterior. -/
noncomputable section
namespace MuThree.Application.DeformedFlower
open SmallWebs MixedHom Polynomial Packing
open scoped Polynomial
variable {I K : Type} [Field K]

abbrev Dots := Fin 6 → Fin 3
def dotDegree (d : Dots) : ℕ := ∑ i, 2*(d i).val
abbrev ArcEnds (K : Type) [Field K] := Dots → K[X]

def GradedZero (z : ArcEnds K) := ∀ d j, dotDegree d + 6*j ≠ 0 → (z d).coeff j=0
def atZero (z : ArcEnds K) (d : Dots) : K := (z d).coeff 0

theorem constant_coordinate (z : ArcEnds K) (h : GradedZero z) (d : Dots) :
    z d=Polynomial.C (atZero z d) := by
  ext j
  cases j with
  | zero => simp [atZero]
  | succ j => simp [h d (j+1) (by omega)]

/-- On the circle-decomposition coordinates the identity has six
undotted arcs. This is a basis vector in degree zero. -/
def unitArc : ArcEnds K := fun d => if d=0 then 1 else 0

private theorem unit_graded : GradedZero (unitArc : ArcEnds K) := by
  intro d j h
  by_cases zero : d=0
  · subst d
    have positive : j≠0 := by intro z; subst j; simp [dotDegree] at h
    simp [unitArc,Polynomial.coeff_one,positive]
  · simp [unitArc,zero]

/-- The ordinary base change and grading of the composition of any pair
of degree-zero foams from and to the matching. The constant coefficient
is read using the actual integral scalar coordinate of the matching
cylinder. Neither the signed two nor any universal lift of it is an input. -/
structure Composition (K : Type) [Field K] (F : FoamInterpretation) where
  stack : State (F.hom flower).projection → State (F.hom flower).inclusion → ArcEnds K
  graded : ∀ p i, GradedZero (stack p i)
  specialize : ∀ p i d, atZero (stack p i) d =
    ((F.hom flower).scalar p i : K) * atZero unitArc d

def scalar (F : FoamInterpretation) : ℤ := (F.hom flower).scalar (F.p flower) (F.i flower)

theorem signed_two (F : FoamInterpretation) : scalar F=2 ∨ scalar F= -2 := by
  have value := (ring_and_theta F).1.2.2.1
  change (scalar F).natAbs=2 at value
  omega

theorem scalar_ne (F : FoamInterpretation) (two : (2:K)≠0) : (scalar F : K)≠0 := by
  rcases signed_two F with h|h <;> simpa [h] using two

/-- The deformed local composite is literally the same signed multiple
of the identity at every value of c. -/
theorem universal_composite (F : FoamInterpretation) (H : Composition K F) :
    H.stack (F.p flower) (F.i flower) = (scalar F : K) • unitArc := by
  funext d
  change H.stack (F.p flower) (F.i flower) d=(scalar F : K) • (unitArc d : K[X])
  calc
    _ = Polynomial.C (atZero (H.stack (F.p flower) (F.i flower)) d) :=
      constant_coordinate _ (H.graded (F.p flower) (F.i flower)) d
    _ = (scalar F : K) • Polynomial.C (atZero unitArc d) := by rw [H.specialize]; simp [scalar,Polynomial.smul_C]
    _ = _ := congrArg ((scalar F : K) • ·) (constant_coordinate (unitArc : ArcEnds K) unit_graded d).symm

variable [DecidableEq I]

/-- Gluing one local endomorphism to an arbitrary exterior with fixed
colors. A vertical exterior is linear and carries the matching identity to
the identity. Composing disjoint local diagrams in either order is the
same foam. These general laws apply before normalization. -/
structure Exterior (F : FoamInterpretation) (H : Composition K F) where
  cap (U : Finset I) (a : I) : Mat (U.erase a) U K
  cup (U : Finset I) (a : I) : Mat U (U.erase a) K
  glue (U : Finset I) (a : I) : ArcEnds K →ₗ[K] Mat (U.erase a) (U.erase a) K
  cylinder (U : Finset I) (a : I) (ha : a∈U) : glue U a unitArc=1
  stacking (U : Finset I) (a : I) (ha : a∈U) :
    cap U a*cup U a=glue U a (H.stack (F.p flower) (F.i flower))
  apart (U : Finset I) (a b : I) (ha : a∈U) (hb : b∈U) (hne : a≠b) :
    (cup U b*cap U b)*cup U a=cup U a*(cup (U.erase a) b*cap (U.erase a) b)

def normalized (F : FoamInterpretation) (H : Composition K F) (G : Exterior (I:=I) F H)
    (two : (2:K)≠0) : Cups I K where
  cap U a := (scalar F : K)⁻¹ • G.cap U a
  cup := G.cup
  retract U a h := by
    rw [Matrix.smul_mul,G.stacking U a h,universal_composite F H,map_smul,G.cylinder U a h,smul_smul,
      inv_mul_cancel₀ (scalar_ne F two),one_smul]
  disjoint U a b ha hb ne := by
    rw [Matrix.mul_smul,Matrix.smul_mul,G.apart U a b ha hb ne,Matrix.mul_smul,Matrix.mul_smul]

theorem fixed_sector [CharZero K] (F : FoamInterpretation) (H : Composition K F) (G : Exterior (I:=I) F H)
    (U : Finset I) (xs : List (I×Bool)) (disjoint : (xs.map Prod.fst).Nodup)
    (contained : ∀p∈xs,p.1∈U) :
    sector (normalized F H G (by norm_num)) U xs ≠ 0 :=
  sector_nonzero _ U xs disjoint contained

end MuThree.Application.DeformedFlower
