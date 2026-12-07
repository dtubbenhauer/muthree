import Applications.Regular
import Guralnick.AbsoluteIrreducibility
import Guralnick.SLQuotient

noncomputable section
namespace MuThree.Application
open Guralnick Cohomology HighestWeight

/-- Giving a prime-field form means giving a vector space over the prime
field inside the actual representation, and an equivariant identification
of its scalar extension. The injection is only used to descend the center. -/
structure FieldForm (p : ℕ) [Fact p.Prime] {G : Type} [Group G]
    (B : Rep (ZMod p) G) (A : Rep (PrimeClosure p) G) where
  inclusion : B →+ A
  injective : Function.Injective inclusion
  equivariant : ∀ g v, inclusion (B.ρ g v) = A.ρ g (inclusion v)
  extension : (scalarExtension (PrimeClosure p) B) ≃ₗ[PrimeClosure p] A
  intertwines : ∀ g v, extension ((scalarExtension (PrimeClosure p) B).ρ g v) =
    A.ρ g (extension v)

theorem form_center (p : ℕ) [Fact p.Prime] {G : Type} [Group G]
    {B : Rep (ZMod p) G} {A : Rep (PrimeClosure p) G} (F : FieldForm p B A)
    (S : Subgroup G) [Representation.IsTrivial (A.ρ.comp S.subtype)] :
    Representation.IsTrivial (B.ρ.comp S.subtype) := by
  constructor
  intro z
  apply LinearMap.ext
  intro v
  apply F.injective
  change F.inclusion (B.ρ z.val v) = F.inclusion v
  rw [F.equivariant]
  exact Representation.isTrivial_apply (A.ρ.comp S.subtype) z _

theorem quotient_absolute {k G : Type} [Field k] [Group G] (B : Rep k G)
    (S : Subgroup G) [S.Normal] [Representation.IsTrivial (B.ρ.comp S.subtype)]
    (simple : AbsolutelyIrreducible B) : AbsolutelyIrreducible (B.ofQuotient S) := by
  refine ⟨simple.1, ?_⟩
  intro V invariant
  exact simple.2 V (fun g x hx => invariant (g : G ⧸ S) x hx)

/-- Standard all-degree comparison for finite groups over a field:
flat extension of cochains and prime-to-characteristic inflation. Both
formulas use Mathlib's actual cohomology in degree d. -/
structure FiniteComparison (p : ℕ) [Fact p.Prime] : Prop where
  baseChange : ∀ {G : Type} [Group G] [Finite G] (B : Rep (ZMod p) G)
    (A : Rep (PrimeClosure p) G), FiniteDimensional (ZMod p) B →
    FieldForm p B A → ∀ d, finiteDimension B d = finiteDimension A d
  inflation : ∀ {G : Type} [Group G] [Finite G] (B : Rep (ZMod p) G)
    (S : Subgroup G) [S.Normal] [Representation.IsTrivial (B.ρ.comp S.subtype)],
    ¬ p ∣ Nat.card S → ∀ d, finiteDimension (B.ofQuotient S) d = finiteDimension B d

/-- Descend one prime-field representation to PSL. The result compares
its actual group cohomology with that of the given algebraic-closure
representation on the finite SL in all degrees simultaneously. -/
theorem descend (n p : ℕ) (hn : 0<n) [Fact p.Prime]
    [IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin n) (ZMod p))]
    (wt : Weights.RootLattice n) (A : Rep (PrimeClosure p) (SL n (PrimeClosure p)))
    (simple : SimpleHighestWeight A wt.val) (B : Rep (ZMod p) (SL n (ZMod p)))
    (dim : FiniteDimensional (ZMod p) B) (absolute : AbsolutelyIrreducible B)
    (nontriv : B.ρ≠1) (form : FieldForm p B (restrictPrime n p A)) (comp : FiniteComparison p) :
    ∃ V : Rep (ZMod p) (Matrix.ProjectiveSpecialLinearGroup (Fin n) (ZMod p)),
      AbsolutelyAdmissible V ∧ ∀ d, finiteDimension V d = finiteDimension (restrictPrime n p A) d := by
  let S := Subgroup.center (SL n (ZMod p))
  letI : Representation.IsTrivial ((restrictPrime n p A).ρ.comp S.subtype) :=
    SLQuotient.restriction_center_trivial n p hn wt A simple.2.1 simple.2.2
  letI := form_center p form S
  refine ⟨B.ofQuotient S, ⟨dim, CentralQuotient.representation_faithful_of_simple _
    (SLQuotient.quotient_nontrivial B S nontriv), quotient_absolute B S absolute⟩, ?_⟩
  have primeTo : ¬ p ∣ Nat.card S := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.not_dvd_of_pos_of_lt Fintype.card_pos (SLQuotient.center_card_lt_prime n p hn)
  intro d
  exact (comp.inflation B S primeTo d).trans (comp.baseChange B _ dim form d)

end MuThree.Application
