import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Ring

/-! Torsion descent along ℤ → ℤ_p for the integral cokernel in
Corollary 4F.2. The argument uses flatness and the scalar reduction
ℤ_p/(p^e) ≅ ℤ/(p^e). -/
noncomputable section
namespace MuThree.Application.Primary
open TensorProduct

variable (p : ℕ) [Fact p.Prime]

/-- Over ℤ every ideal is principal. Tensoring its inclusion with
ℤ_p is injective because a nonzero integer acts injectively. -/
theorem padic_flat : Module.Flat ℤ ℤ_[p] := by
  apply Module.Flat.iff_lift_lsmul_comp_subtype_injective.mpr
  intro I _
  let g : I := ⟨Submodule.IsPrincipal.generator I,Submodule.IsPrincipal.generator_mem I⟩
  have pure (z : I ⊗[ℤ] ℤ_[p]) : ∃a : ℤ_[p],z=g⊗ₜ[ℤ]a := by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0,by simp⟩
    | tmul i a =>
      obtain ⟨c,hc⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp i.property
      have eq : i=c • g := Subtype.ext hc
      exact ⟨c • a,by rw [eq,TensorProduct.smul_tmul]⟩
    | add x y hx hy =>
      obtain ⟨a,rfl⟩ := hx;obtain ⟨b,rfl⟩ := hy
      exact ⟨a+b,(TensorProduct.tmul_add _ _ _).symm⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro z zero
  obtain ⟨a,rfl⟩ := pure z
  change g.1 • a=0 at zero
  by_cases h : g.1=0
  · rw [show g=0 from Subtype.ext h];simp
  · have nz : (g.1 : ℤ_[p])≠0 := by exact_mod_cast h
    have az : a=0 := (mul_eq_zero.mp (show (g.1 : ℤ_[p])*a=0 by simpa [zsmul_eq_mul] using zero)).resolve_left nz
    simp [az]

variable {G : Type} [AddCommGroup G]

private theorem residue (e : ℕ) (t : ℤ_[p]) :
    ∃n : ℕ, ∃z : ℤ_[p], t=(n : ℤ_[p])+(p^e : ℕ) • z := by
  let k := (PadicInt.toZModPow e t).val
  have found : t-(k : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow e) := by
    change PadicInt.toZModPow e (t-(k : ℤ_[p]))=0
    simp [k]
  rw [PadicInt.ker_toZModPow,Ideal.mem_span_singleton] at found
  obtain ⟨z,hz⟩ := found
  refine ⟨k,z,?_⟩
  rw [nsmul_eq_mul,Nat.cast_pow,←hz];ring

/-- Every tensor with second factor of exponent p^e is a tensor with
first factor one. This makes no finite generation assumption. -/
theorem torsion_pure (e : ℕ) (bound : ∀g : G, (p^e) • g=0) (z : ℤ_[p]⊗[ℤ]G) :
    ∃g : G,z=(1 : ℤ_[p])⊗ₜ[ℤ]g := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0,by simp⟩
  | tmul t g =>
    obtain ⟨k,s,eq⟩ := residue p e t
    refine ⟨k • g,?_⟩
    rw [eq,TensorProduct.add_tmul,TensorProduct.smul_tmul,bound,TensorProduct.tmul_zero,add_zero]
    rw [←TensorProduct.smul_tmul]
    simp
  | add x y a b =>
    obtain ⟨u,rfl⟩ := a;obtain ⟨v,rfl⟩ := b
    exact ⟨u+v,(TensorProduct.tmul_add _ _ _).symm⟩

/-- A p-power-torsion element of the scalar extension lifts to an
integral element annihilated by the same p-power. -/
theorem lift_torsion (e : ℕ) (z : ℤ_[p]⊗[ℤ]G) (ann : (p^e) • z=0) :
    ∃g : G,(p^e) • g=0 ∧ (1 : ℤ_[p])⊗ₜ[ℤ]g=z := by
  letI := padic_flat p
  let h : G→ₗ[ℤ]G := (p^e : ℤ) • LinearMap.id
  have ex := Module.Flat.lTensor_exact ℤ_[p] h.exact_subtype_ker_map
  have zero : h.lTensor ℤ_[p] z=0 := by
    simp only [h,LinearMap.lTensor_smul,LinearMap.lTensor_id,LinearMap.smul_apply,LinearMap.id_apply]
    exact_mod_cast ann
  obtain ⟨u,hu⟩ := (ex z).mp zero
  have bound (g : LinearMap.ker h) : (p^e) • g=0 := by
    apply Subtype.ext
    have eq := g.property
    change (p^e : ℤ) • g.1=0 at eq
    exact_mod_cast eq
  obtain ⟨g,rfl⟩ := torsion_pure p e bound u
  exact ⟨g.1,congrArg Subtype.val (bound g),hu⟩

end MuThree.Application.Primary
