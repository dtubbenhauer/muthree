import Applications.OrderFoams
import MuThree.Order
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic

noncomputable section
namespace MuThree.Application.Orders
open scoped TensorProduct
variable {A K : Type} [Ring A] [Field K] {z : A}

private def integralBasis (B : Standard z) : Basis (Fin 2) ℤ A :=
  Basis.ofEquivFun (B.chart.toIntLinearEquiv.trans (LinearEquiv.finTwoArrow ℤ ℤ).symm)

private theorem basis_values (B : Standard z) : integralBasis B 0=1 ∧ integralBasis B 1=z := by
  let E := B.chart.toIntLinearEquiv.trans (LinearEquiv.finTwoArrow ℤ ℤ).symm
  have val (i : Fin 2) : B.chart (integralBasis B i)=((Pi.single i 1 : Fin 2 → ℤ) (0:Fin 2),(Pi.single i 1 : Fin 2 → ℤ) (1:Fin 2)) := by
    change B.chart (Basis.ofEquivFun E i)=_
    rw [Basis.coe_ofEquivFun]
    change B.chart (B.chart.symm _) = _
    exact B.chart.apply_symm_apply _
  constructor
  · apply B.chart.injective
    rw [val,B.unit]
    decide
  · apply B.chart.injective
    rw [val,B.root]
    decide

def fieldChart (K : Type) [Field K] (B : Standard z) : K ⊗[ℤ] A ≃ₗ[K] K×K :=
  ((integralBasis B).baseChange K).equivFun.trans (LinearEquiv.finTwoArrow K K)

theorem field_values (B : Standard z) : fieldChart K B 1=(1,0) ∧
    fieldChart K B ((1:K) ⊗ₜ[ℤ] z)=(0,1) := by
  let b := (integralBasis B).baseChange K
  have c (i : Fin 2) : fieldChart K B (b i)=(if i=0 then 1 else 0, if i=1 then 1 else 0) := by
    change (b.equivFun (b i) 0,b.equivFun (b i) 1)=_
    simp
  have bv := basis_values B
  constructor
  · have eqn : b 0=1 := by rw [show b 0=1 ⊗ₜ[ℤ] integralBasis B 0 from Basis.baseChange_apply K _ _,bv.1];rfl
    rw [←eqn,c]
    simp
  · have eqn : b 1=(1:K) ⊗ₜ[ℤ] z := by rw [show b 1=1 ⊗ₜ[ℤ] integralBasis B 1 from Basis.baseChange_apply K _ _,bv.2]
    rw [←eqn,c]
    simp

private theorem field_product (B : Standard z) (n : ℕ) (sq : z*z=(n:ℤ) • z)
    (x y : K ⊗[ℤ] A) : fieldChart K B (x*y) =
      MuThree.Order.mul (n:K) (fieldChart K B x) (fieldChart K B y) := by
  let Q := fieldChart K B
  let t := (1:K) ⊗ₜ[ℤ] z
  have Q1 : Q 1=(1,0) := (field_values B).1
  have Qt : Q t=(0,1) := (field_values B).2
  have tsq : t*t=(n:K) • t := by
    change ((1:K) ⊗ₜ[ℤ] z)*((1:K) ⊗ₜ[ℤ] z)=_
    rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,sq,←TensorProduct.smul_tmul (n:ℤ) (1:K) z]
    simp [t,TensorProduct.smul_tmul',zsmul_eq_mul]
  have norm (v : K ⊗[ℤ] A) : v=(Q v).1 • 1 + (Q v).2 • t := by
    apply Q.injective
    rw [map_add,map_smul,map_smul,Q1,Qt]
    ext <;> simp
  change Q (x*y)=MuThree.Order.mul (n:K) (Q x) (Q y)
  calc _ = Q (((Q x).1 • 1 + (Q x).2 • t)*((Q y).1 • 1 + (Q y).2 • t)) :=
        congrArg Q (congrArg₂ (·*·) (norm x) (norm y))
       _ = _ := by
         simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,tsq,map_add,map_smul,Q1,Qt]
         apply Prod.ext <;> simp [MuThree.Order.mul] <;> ring

/-- The divisibility test holds on the actual tensor product of the integral order
with any field, including fields of characteristic two. -/
theorem base_change_divisor (K : Type) [Field K] (p : ℕ) [CharP K p] (n : ℕ)
    (B : Standard z) (sq : z*z=(n:ℤ) • z) :
    (∃ e : K ⊗[ℤ] A, e*e=e ∧ e≠0 ∧ e≠1) ↔ ¬p∣n := by
  let Q := fieldChart K B
  have Q1 : Q 1=(1,0) := (field_values B).1
  have Q0 : Q 0=(0,0) := map_zero _
  rw [←MuThree.Order.divisor_test K p n]
  constructor
  · rintro ⟨e,h,h0,h1⟩
    refine ⟨Q e,(field_product B n sq e e).symm.trans (congrArg Q h),?_,?_⟩
    · exact fun h => h0 (Q.injective (h.trans Q0.symm))
    · exact fun h => h1 (Q.injective (h.trans Q1.symm))
  · rintro ⟨e,h,h0,h1⟩
    refine ⟨Q.symm e,Q.injective ?_,?_,?_⟩
    · rw [show Q (Q.symm e*Q.symm e)=_ from field_product B n sq _ _,Q.apply_symm_apply]
      exact h
    · intro he
      exact h0 ((Q.apply_symm_apply e).symm.trans ((congrArg Q he).trans Q0))
    · intro he
      exact h1 ((Q.apply_symm_apply e).symm.trans ((congrArg Q he).trans Q1))

/-- When n survives in the field, evaluation at n and at 0 splits the
actual base-changed endomorphism ring into two copies of the field. -/
def split_fiber (K : Type) [Field K] (n : ℕ) (hn : (n:K)≠0)
    (B : Standard z) (sq : z*z=(n:ℤ) • z) : K ⊗[ℤ] A ≃+* K×K where
  toFun x := MuThree.Order.ev (n:K) (fieldChart K B x)
  invFun x := (fieldChart K B).symm (MuThree.Order.lift (n:K) x)
  left_inv x := by dsimp only; rw [MuThree.Order.lift_ev hn,LinearEquiv.symm_apply_apply]
  right_inv x := by dsimp only; rw [LinearEquiv.apply_symm_apply,MuThree.Order.ev_lift hn]
  map_mul' x y := by rw [field_product B n sq,MuThree.Order.ev_mul];rfl
  map_add' x y := by rw [map_add];apply Prod.ext <;> simp [MuThree.Order.ev] <;> ring

open BinaryGeometry.IntegerPairings BinaryGeometry.IntegralStages

/-- The divisibility criterion for the endomorphism algebra of each binary
word, on ordinary integral endomorphisms base-changed to the stated field. -/
theorem binary_fiber {S : PrismRungs.Spider} {E : PrismRungs.PlanarEvaluation S}
    (D : BinaryGeometry.DigonLaw.Rules E) (n : ℕ) (large : 4≤n)
    (F : Interpretation S E (BinaryRail.wordFor n)) (T : FoamProduct F A)
    (basis : Basis (Fin 2) ℤ A) (K : Type) [Field K] (p : ℕ) [CharP K p] :
    (∃ e : K ⊗[ℤ] A, e*e=e ∧ e≠0 ∧ e≠1) ↔ ¬p∣n := by
  let m := F.maps.pair.scalar (projectionOf F) (inclusionOf _ F.integral)
  have hm : m.natAbs=n := (binary_full D n large F).2.2.1
  have signs : m=(n:ℤ) ∨ m= -(n:ℤ) := by omega
  have size : (2:ℤ)≤n := by omega
  obtain ⟨z,sq,prim⟩ : ∃ z : A, z*z=(n:ℤ) • z ∧ Primitive z := by
    rcases signs with pos|neg
    · exact ⟨raw T,(raw_sq T).trans (congrArg (· • raw T) pos),raw_primitive T⟩
    · refine ⟨-raw T,?_,?_⟩
      · rw [neg_mul_neg,raw_sq,show F.maps.pair.scalar _ _=m from rfl,neg,neg_smul,smul_neg]
      · intro k a eqn
        apply raw_primitive T k (-a)
        rw [smul_neg,←eqn,neg_neg]
  exact base_change_divisor K p n (standard_basis basis z _ size sq prim).some sq

end MuThree.Application.Orders
