import Applications.OddPacking
import Applications.HoneycombExpansion
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Characteristic-zero descent of the ordinary honeycomb projectors.
The semisimple color calculation is performed over a splitting field (in the
manuscript, ℂ). Its normalized products come from the same original diagrams
over ℤ[1/2]. They therefore survive in the ordinary foam algebra over every
characteristic-zero field, including fields where X³−1 does not split. -/

noncomputable section
namespace MuThree.Application.HoneycombDescent

open Honeycomb Honeycomb.Patches DeformedFlower SmallWebs
open scoped TensorProduct Polynomial

/-- The coefficient map exists over every field of characteristic zero. -/
def coefficientAlgebra (k : Type) [Field k] [CharZero k] : Algebra Dyadic k :=
  (IsLocalization.Away.lift (S:=Dyadic) (g:=Int.castRingHom k) (2 : ℤ)
    (by simp)).toAlgebra

theorem coefficient_injective (k : Type) [Field k] [CharZero k] [Algebra Dyadic k] :
    Function.Injective (algebraMap Dyadic k) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (2 : ℤ))
    (algebraMap Dyadic k)).mpr
  intro a b
  constructor
  · exact congrArg (algebraMap Dyadic k)
  · intro h
    have eq : (a:k)=(b:k) := by simpa using h
    exact congrArg (algebraMap ℤ Dyadic) (Int.cast_injective.eq_iff.mp eq)

abbrev change (k D : Type) [Field k] [Algebra Dyadic k] [Ring D] [Algebra Dyadic D] :
    D →+* k ⊗[Dyadic] D := (Algebra.TensorProduct.includeRight : D →ₐ[Dyadic] k ⊗[Dyadic] D).toRingHom

/-- A dyadic basis proves injectivity after changing to any characteristic-zero
field, also for noncommutative endomorphism algebras. -/
theorem base_injective (k : Type) [Field k] [CharZero k] [Algebra Dyadic k]
    {D J : Type} [Ring D] [Algebra Dyadic D] (b : Basis J Dyadic D) :
    Function.Injective (change k D) := by
  letI : Module.Free Dyadic D := Module.Free.of_basis b
  exact Algebra.TensorProduct.includeRight_injective (coefficient_injective k)

/-- The coefficient structure for any odd-characteristic field. -/
def oddAlgebra (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (odd : p≠2) :
    Algebra Dyadic k := by
  have nonzero : (2:k)≠0 := by
    intro zero
    have divides : p∣2 := (CharP.cast_eq_zero_iff k p 2).mp (by simpa using zero)
    exact odd ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp divides)
  exact (IsLocalization.Away.lift (S:=Dyadic) (g:=Int.castRingHom k) (2:ℤ)
    (by simpa using isUnit_iff_ne_zero.mpr nonzero)).toAlgebra

private theorem residue_dvd (k : Type) [Field k] (p : ℕ) [CharP k p] [Algebra Dyadic k]
    (x : Dyadic) (vanishes : algebraMap Dyadic k x=0) : (p:Dyadic)∣x := by
  obtain ⟨n,a,repr⟩ := IsLocalization.Away.surj (2:ℤ) x
  have repr : x*(2:Dyadic)^n=(a:Dyadic) := by simpa using repr
  have zero := congrArg (algebraMap Dyadic k) repr
  have az : (a:k)=0 := by simpa [vanishes] using zero.symm
  obtain ⟨z,hz⟩ := (CharP.intCast_eq_zero_iff k p a).mp az
  apply (dyadic_two_unit.pow n).dvd_mul_right.mp
  rw [repr,hz]
  exact ⟨(z:Dyadic),by simp⟩

/-- Vanishing in the actual ordinary scalar extension forces every original
coefficient to vanish modulo p. The basis computation uses pure tensors. -/
theorem residue_coordinates (k : Type) [Field k] (p : ℕ) [CharP k p] [Algebra Dyadic k]
    {D J : Type} [Ring D] [Algebra Dyadic D] (b : Basis J Dyadic D)
    (z : D) (vanishes : change k D z=0) (j : J) : (p:Dyadic)∣b.repr z j := by
  apply residue_dvd k p
  change (1:k) ⊗ₜ[Dyadic] z=0 at vanishes
  have coord := congrArg (fun w => (b.baseChange k).repr w j) vanishes
  simpa [Basis.baseChange_repr_tmul,Algebra.smul_def] using coord

variable {I D : Type} [Fintype I] [Ring D]

/-- The labels of the ordinary nonzero orthogonal idempotents are retained
when the coefficient field changes. -/
def Sectors (q : I→D) : Prop :=
  (∀i, IsIdempotentElem (q i) ∧ q i ≠ 0) ∧ Pairwise (fun i j=>q i*q j=0) ∧ ∑i,q i=1

private theorem transport {E T : Type} [Ring E] [Ring T] (q : I → D)
    (g : D →+* E) (f : D →+* T) (hg : Function.Injective g)
    (hf : Function.Injective f) (s : Sectors (fun i=>g (q i))) :
    Sectors (fun i=>f (q i)) := by
  obtain ⟨hs,hp,ht⟩ := s
  constructor
  · intro i
    have hi : IsIdempotentElem (q i) := hg (by simpa using (hs i).1.eq)
    exact ⟨by change f (q i)*f (q i)=f (q i); rw [←map_mul,hi.eq],
      fun z => (hs i).2 ((congrArg g (hf (z.trans f.map_zero.symm))).trans g.map_zero)⟩
  constructor
  · intro i j different
    have zero : q i*q j=0 := hg (by simpa using hp different)
    rw [←map_mul,zero,map_zero]
  · have total : ∑i,q i=1 := hg (by simpa using ht)
    rw [←map_sum,total,map_one]

/-- Compare a homogeneous diagram in the degree-zero integral algebra
with its image in the full ordinary special fiber. An injective inclusion
suffices to transport the projector identities. -/
theorem characteristic_zero {k A R : Type} [Field k] [CharZero k] [Algebra Dyadic k]
    [Ring A] [Algebra k A] [Algebra k[X] A] [Ring R] [Algebra k R]
    {D B J : Type} [Ring D] [Algebra Dyadic D] [Fintype B]
    (L : ℕ) (F : FoamInterpretation) (H : Composition k F)
    (G : Exterior (I:=Hex L) F H) (S : Gluing F H G Finset.univ A)
    (basis : Basis B k[X] A) (reduce : A →ₐ[k] R)
    (fiber : ∀z, reduce z=0 → ∀i,(basis.repr z i).coeff 0=0)
    (integral : Hex L → D) (dyadicBasis : Basis J Dyadic D)
    (ordinary : (k ⊗[Dyadic] D) →+* R) (embeds : Function.Injective ordinary)
    (onDiagram : ∀i, ordinary (change k D (integral i))=reduce (S.sandwich i unitArc))
    (K : Type) [Field K] [CharZero K] [Algebra Dyadic K] :
    Sectors (fun f => change K D (integralPacked L F integral f)) := by
  let g : D →+* R := ordinary.comp (change k D)
  have compares (f) := map_integralPacked L F H G S reduce integral g onDiagram f
  refine transport (T:=K ⊗[Dyadic] D) (integralPacked L F integral) g (change K D)
    (embeds.comp (base_injective k dyadicBasis)) (base_injective K dyadicBasis) ?_
  unfold Sectors
  simp_rw [compares]
  exact ordinary_family L F H G S basis reduce.toRingHom fiber

/-- Reduction of every physical sector over any odd-characteristic field.
Only the ordinary comparison of the raw diagram over the splitting field
is supplied. The target is the scalar extension of the dyadic degree-zero
endomorphism algebra. Its reduction and its kernel are computed here. -/
theorem odd_characteristic {k A R : Type} [Field k] [CharZero k] [Algebra Dyadic k]
    [Ring A] [Algebra k A] [Algebra k[X] A] [Ring R] [Algebra k R]
    {D B J : Type} [Ring D] [Algebra Dyadic D] [Fintype B] [Fintype J]
    (L : ℕ) (F : FoamInterpretation) (H : Composition k F)
    (G : Exterior (I:=Hex L) F H) (S : Gluing F H G Finset.univ A)
    (basis : Basis B k[X] A) (reduce : A →ₐ[k] R)
    (fiber : ∀z, reduce z=0 → ∀i,(basis.repr z i).coeff 0=0)
    (integral : Hex L → D) (dyadicBasis : Basis J Dyadic D)
    (ordinary : (k ⊗[Dyadic] D) →+* R) (embeds : Function.Injective ordinary)
    (onDiagram : ∀i, ordinary (change k D (integral i))=reduce (S.sandwich i unitArc))
    (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra Dyadic K]
    (odd : p≠2) (f : Hex L→Bool) : change K D (integralPacked L F integral f)≠0 :=
  all_odd_sectors (T:=K ⊗[Dyadic] D) L F H G S basis reduce fiber integral (ordinary.comp (change k D))
    (embeds.comp (base_injective k dyadicBasis)) onDiagram dyadicBasis p odd
    (change K D) (residue_coordinates K p dyadicBasis) f

theorem Sectors.distinct {q : I → D} (s : Sectors q) : Function.Injective q := by
  intro i j h
  by_contra different
  have z : q i*q j=0 := s.2.1 different
  rw [←h,(s.1 i).1.eq] at z
  exact (s.1 i).2 z

/-- The family consists of one distinct projector for each subset of the
full signed packing, including in both ordinary boundary conventions. -/
theorem Sectors.card {L : ℕ} {q : (Hex L → Bool) → D} (s : Sectors q) :
    letI := Classical.decEq D
    (Finset.univ.image q).card=2^Fintype.card (Hex L) := by
  classical
  rw [Finset.card_image_of_injective _ s.distinct,Finset.card_univ,Fintype.card_fun,Fintype.card_bool]

theorem Sectors.exponential {L : ℕ} {q : (Hex L → Bool) → D} (s : Sectors q)
    (large : 8192*(65+1)≤L) :
    letI := Classical.decEq D
    2^(L^2/512)≤(Finset.univ.image q).card := by
  classical
  rw [s.card]
  have margin := packing_margin L 65 large
  have square := HoneycombExpansion.square_card (r:=(L-2)/8) (L:=L) (by omega)
  apply Nat.pow_le_pow_right (by decide)
  change ((L-2)/8+1)^2≤_ at square
  unfold squarePacking at margin
  omega

end MuThree.Application.HoneycombDescent
