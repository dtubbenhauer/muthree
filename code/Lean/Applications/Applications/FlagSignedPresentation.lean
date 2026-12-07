import Applications.FlagPhysicalFamily
import Applications.SignedWebEquivalence
import Applications.RouquierEvaluation

/-! The comparison between the two residue categories is induced by the
base change of the integral LQR diagram map for the actual signed weight.
The two separate coordinatizations below give each project's own word
presentation. Neither identifies a web label with a Dynkin label. -/
set_option maxHeartbeats 1200000
noncomputable section
namespace MuThree.Application.FlagSignedPresentation
open CategoryTheory Limits Idempotents FlagOriginal FlagKwon FoamWordComparison CyclotomicFoams
open SignedWebEquivalence GradedWords IntegralWebProjectives
open scoped TensorProduct
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {r p : ℕ} (T : Rectangle r 3) (C A : Type)
  [Category.{0} C] [Preadditive C] [HasFiniteBiproducts C]
  [Category.{0} A] [Preadditive A] [HasFiniteBiproducts A]

abbrev SourceRing := KLRWord (n:=strands T) r (beta T)

/-- Primitive action before the integral comparison: LQR's generators
and relations, thickness relations, scalar extension of those generators,
and Rouquier's universal theorem for a highest-weight object. -/
structure Action (R U : Type) [Ring R] [Ring U] where
  extend : R →+* U
  faithful : Function.Injective extend
  generator : Gen (2*r-1) (strands T) → R
  relations : KLR (fun _=>false) (beta T) (extend ∘ generator)
  facets : Facets (rectangle r) generator
  fields : RouquierEvaluation.Fields (2*r-1) (strands T) r (beta T)
    (reorient (fun _=>false) (toSink r) generator)

def Action.diagram {R U : Type} [Ring R] [Ring U] (a : Action T R U) :=
  RouquierEvaluation.diagramData a.extend a.faithful a.generator a.relations a.facets a.fields

/-- Grading after coefficient extension. A homogeneous element is a
finite sum of scalar multiples of integral elements of the same degree;
this is the graded Hom base-change theorem. -/
structure TensorGrading (k R : Type) [CommRing k] [Ring R] where
  integral : Grading R
  scaled : Grading (k ⊗[ℤ] R)
  pure (d : ℤ) (a : k) (z : R) (h : z∈integral.part d) : a ⊗ₜ[ℤ] z ∈ scaled.part d
  span (d : ℤ) (x : k ⊗[ℤ] R) (h : x∈scaled.part d) :
    ∃l : List (k×R),(∀a∈l,a.2∈integral.part d) ∧ (l.map (fun t=>t.1 ⊗ₜ[ℤ] t.2)).sum=x

theorem scaled_preserves {k R U : Type} [CommRing k] [Ring R] [Ring U]
    (G : TensorGrading k R) (H : TensorGrading k U) (e : R ≃+* U)
    (f : (k ⊗[ℤ] R) ≃+* (k ⊗[ℤ] U))
    (square : ∀(a:k)(z:R),f (a ⊗ₜ[ℤ] z)=a ⊗ₜ[ℤ] e z)
    (h : preserves G.integral H.integral e) : preserves G.scaled H.scaled f := by
  intro d x deg
  obtain ⟨l,mem,rfl⟩:=G.span d x deg
  rw [map_list_sum]
  apply (H.scaled.part d).list_sum_mem
  intro y hy
  obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hy
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hz
  exact (square a.1 a.2) ▸ H.pure _ _ _ (h _ _ (mem a ha))

/-- The strong-action data entering 4C.1, one model of the foam word
endomorphism ring, and the matrix definition of graded cyclotomic
projectives. The target generation uses ordinary words and integral
splittings of the nonelliptic basis webs. -/
structure Words (k : Type) [CommRing k] where
  R : Type
  [ring : Ring R]
  Tgt : Type
  [ringTgt : Ring Tgt]
  [finite : Module.Finite ℤ R]
  [flat : Module.Flat ℤ (SourceRing T)]
  action : Action T R Tgt
  sourceGrading : TensorGrading k (SourceRing T)
  targetGrading : TensorGrading k R
  sourceDirect : Direct sourceGrading.scaled
  targetDirect : Direct targetGrading.scaled
  generated (d z) (h : z∈sourceGrading.integral.part d) :
    GradedExpression (diagram (edge:=toSink r) (β:=beta T) (highest:=coefficient r)) crossingDegree d z
  elementary (a) : action.generator a∈targetGrading.integral.part (crossingDegree a)
  [shift : HasShift C ℤ]
  endWords : ShiftedEnd C targetGrading.scaled
  diagrams : Webs targetGrading.scaled endWords
  klrPresentation : Karoubi A ≌ Karoubi (Mat_ (ShiftWord sourceGrading.scaled))
attribute [instance] Words.ring Words.ringTgt Words.finite

variable {T C A} {k : Type} [CommRing k]

theorem integral_degree (W : Words T C A k) :
    letI:=W.flat
    preserves W.sourceGrading.integral W.targetGrading.integral (onWords r (beta T) (W.action.diagram T)) := by
  letI:=W.flat
  apply generated_preserves _ _ _ _ W.generated
  intro g
  change (onWords r (beta T) (W.action.diagram T)) (diagram g)∈W.targetGrading.integral.part (crossingDegree g)
  rw [show onWords r (beta T) (W.action.diagram T) (diagram g)=_ from on_generator _ _ _ g]
  cases g with
  | idem w => exact W.elementary _
  | dot w j => exact W.elementary _
  | cross w j =>
    simp only [reorient,signed]
    split <;> first | exact W.elementary _ | exact (W.targetGrading.integral.part _).neg_mem (W.elementary _)

theorem degree (W : Words T C A k) :
    letI:=W.flat
    preserves W.sourceGrading.scaled W.targetGrading.scaled
      (coefficients r (beta T) (W.action.diagram T) k).toRingEquiv := by
  letI:=W.flat
  exact scaled_preserves W.sourceGrading W.targetGrading _ _ (fun _ _=>rfl) (integral_degree W)

def between {V U : Type} [Ring V] [Ring U] [HasShift C ℤ]
    (G : Grading V) (H : Grading U) (e : V ≃+* U) (degree : preserves G H e)
    (g : Direct G) (h : Direct H) (z : ShiftedEnd C H) (w : Webs H z)
    (projective : Karoubi A ≌ Karoubi (Mat_ (ShiftWord G))) : Karoubi C ≌ Karoubi A :=
  (wordCategory e degree (inverse_preserves e degree g h) z w).symm.trans projective.symm

/-- The web-to-cyclotomic equivalence in the chosen field, oriented to
pull the cyclotomic Brauer character back to the physical web. -/
def equivalence (W : Words T C A k) : Karoubi C ≌ Karoubi A := by
  letI:=W.flat
  letI:=W.shift
  exact between W.sourceGrading.scaled W.targetGrading.scaled
    (coefficients r (beta T) (W.action.diagram T) k).toRingEquiv
    (degree W) W.sourceDirect W.targetDirect W.endWords W.diagrams W.klrPresentation


end MuThree.Application.FlagSignedPresentation
