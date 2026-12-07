import Applications.PackingFamily
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.Data.ZMod.Basic

/-! §5B, lines 2259–2263. The coefficient ring of the ordinary signed
projectors is Z[1/2]. On every odd residue fiber a nonzero integral
idempotent survives. -/
noncomputable section
namespace MuThree.Application.DeformedFlower
open Honeycomb Honeycomb.Patches Packing SmallWebs
open scoped Polynomial
abbrev Dyadic := Localization.Away (2:ℤ)

instance : IsDomain Dyadic :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors (by norm_num : (2:ℤ)≠0))

theorem dyadic_two_unit : IsUnit (2:Dyadic) := by
  simpa using (IsLocalization.Away.algebraMap_isUnit (S:=Dyadic) (2:ℤ))

theorem odd_nonunit (p : ℕ) [Fact p.Prime] (odd : p≠2) : ¬IsUnit (p:Dyadic) := by
  have hp : p.Prime := Fact.out
  have two : (2:ZMod p)≠0 := by
    intro h
    have d : p∣2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp (by simpa using h)
    exact odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d)
  let s : Dyadic→+*ZMod p := IsLocalization.Away.lift (S:=Dyadic) (g:=Int.castRingHom (ZMod p))
    (2:ℤ) (isUnit_iff_ne_zero.mpr (by simpa using two))
  intro unit
  have impossible := unit.map s
  simpa only [map_natCast,ZMod.natCast_self,not_isUnit_zero] using impossible

/-- A finite-free algebra over the dyadic integers. The kernel condition
is the ordinary coefficientwise description of tensoring its basis with
the residue field. No commutativity of the endomorphism algebra is used. -/
theorem odd_fiber {D B R : Type} [Ring D] [Algebra Dyadic D] [Fintype B] [Ring R]
    (b : _root_.Basis B Dyadic D) (p : ℕ) [Fact p.Prime] (odd : p≠2) (red : D→+*R)
    (base : ∀z,red z=0 → ∀i,(p:Dyadic)∣b.repr z i) (e : D) (idemp : IsIdempotentElem e)
    (nonzero : e≠0) : red e≠0 := by
  classical
  intro he
  have h (i : B) := base e he i
  let y : D := ∑i,(h i).choose • b i
  have once : e=(p:Dyadic) • y := by
    apply b.repr.injective
    ext i
    have hy : b.repr y i=(h i).choose := congrFun (b.repr_sum_self (fun k => (h k).choose)) i
    simp only [map_smul,Finsupp.smul_apply,smul_eq_mul,hy]
    exact (h i).choose_spec
  have higher (k : ℕ) : ∃z : D, e=((p:Dyadic)^k) • z := by
    induction k with
    | zero => exact ⟨e,by simp [Algebra.smul_def]⟩
    | succ k ih =>
      obtain ⟨t,ht⟩ := ih
      exact ⟨t*y,calc e = e*e := idemp.symm
                      _ = (((p:Dyadic)^k) • t)*((p:Dyadic) • y) := congrArg₂ (·*·) ht once
                      _ = _ := by rw [Algebra.smul_mul_assoc,Algebra.mul_smul_comm]; simp only [pow_succ,Algebra.smul_def,map_mul,mul_assoc]⟩
  let J : Ideal Dyadic := Ideal.span {(p:Dyadic)}
  have proper : J≠⊤ := fun eq => odd_nonunit p odd (Ideal.span_singleton_eq_top.mp eq)
  have split := Ideal.iInf_pow_eq_bot_of_isDomain J proper
  apply nonzero
  apply b.repr.injective
  ext i
  have mem : b.repr e i∈⨅k : ℕ,J^k := by
    rw [Submodule.mem_iInf]
    intro k
    obtain ⟨z,eqn⟩ := higher k
    change b.repr e i ∈ Ideal.span {(p:Dyadic)} ^ k
    rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    exact ⟨b.repr z i,by rw [eqn,map_smul]; rfl⟩
  rw [split] at mem
  simpa using mem

def dyadicUnit (F : FoamInterpretation) : Dyadicˣ := (show IsUnit (scalar F : Dyadic) by
  rcases signed_two F with h|h <;> simp only [h,Int.cast_ofNat,Int.cast_neg]
  · exact dyadic_two_unit
  · exact dyadic_two_unit.neg).unit

theorem dyadicUnit_val (F : FoamInterpretation) : ((dyadicUnit F : Dyadicˣ):Dyadic) = scalar F :=
  IsUnit.unit_spec _

variable {K A R : Type} [Field K] [CharZero K] [Ring A] [Algebra K A] [Ring R] [Algebra K R]
variable {B : Type} [Fintype B] [Algebra K[X] A]
variable {D : Type} [Ring D] [Algebra Dyadic D]

def integralSite (F : FoamInterpretation) (r : D) : D := ((dyadicUnit F)⁻¹:Dyadicˣ) • r

private theorem unnormalize (F : FoamInterpretation) (r : D) :
    (scalar F) • integralSite F r=r := by
  rw [←Int.cast_smul_eq_zsmul Dyadic]
  change (scalar F : Dyadic) • ((↑(dyadicUnit F)⁻¹:Dyadic) • r)=r
  rw [←dyadicUnit_val F]
  simp only [Algebra.smul_def,←mul_assoc,←map_mul,Units.mul_inv,map_one,one_mul]

/-- Construction over Z[1/2] uses only the original, unnormalized integral
inclusion/projection composites. The comparison to the ordinary generic
fiber is required only on these individual diagrams. -/
def integralPacked (L : ℕ) (F : FoamInterpretation) (r : Hex L → D) (f : Hex L → Bool) : D :=
  ((mask L f).map (fun p => if p.2 then integralSite F (r p.1) else 1-integralSite F (r p.1))).prod

omit [Algebra K[X] A] in
/-- Scalar change of the unnormalized diagram at each site determines
the image of the entire product, including every complementary factor. -/
theorem map_integralPacked (L : ℕ) (F : FoamInterpretation) (H : Composition K F)
    (G : Exterior (I:=Hex L) F H) (S : Gluing F H G Finset.univ A)
    (reduce : A →ₐ[K] R) (integral : Hex L → D) (generic : D→+*R)
    (baseChange : ∀i, generic (integral i)=reduce (S.sandwich i unitArc)) (f : Hex L → Bool) :
    generic (integralPacked L F integral f) = reduce (packed S (mask L f)) := by
  have two : (2:K)≠0 := by norm_num
  have nz := scalar_ne F two
  have each (i : Hex L) : generic (integralSite F (integral i)) = reduce (projector S i) := by
    have mult := congrArg generic (unnormalize F (integral i))
    rw [map_zsmul,baseChange,←Int.cast_smul_eq_zsmul K] at mult
    rw [projector,map_smul,←mult,smul_smul,inv_mul_cancel₀ nz,one_smul]
  simp only [integralPacked,packed,map_list_prod,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro a _
  cases hb : a.2 <;> simp [factor,hb,each]

theorem all_odd_sectors {T J : Type} [Fintype J] [Ring T] (L : ℕ)
    (F : FoamInterpretation) (H : Composition K F) (G : Exterior (I:=Hex L) F H)
    (S : Gluing F H G Finset.univ A) (basis : _root_.Basis B K[X] A)
    (reduce : A →ₐ[K] R) (fiber : ∀z, reduce z=0 → ∀i,(basis.repr z i).coeff 0=0)
    (integral : Hex L → D) (generic : D→+*R) (embeds : Function.Injective generic)
    (baseChange : ∀i, generic (integral i)=reduce (S.sandwich i unitArc))
    (b : _root_.Basis J Dyadic D) (p : ℕ) [Fact p.Prime] (odd : p≠2) (red : D→+*T)
    (reduction : ∀z,red z=0 → ∀i,(p:Dyadic)∣b.repr z i) (f : Hex L → Bool) :
    red (integralPacked L F integral f)≠0 := by
  have compares := map_integralPacked L F H G S reduce integral generic baseChange f
  have actual := (ordinary_family L F H G S basis reduce.toRingHom fiber).1 f
  apply odd_fiber b p odd red reduction
  · apply embeds
    rw [map_mul,compares]
    exact actual.1
  · intro zero
    apply actual.2
    change reduce (packed S (mask L f))=0
    rw [←compares,zero,map_zero]

end MuThree.Application.DeformedFlower
