import Applications.OrderBasis
import Mathlib.RingTheory.AdjoinRoot

noncomputable section
namespace MuThree.Application.Orders
open Polynomial
open scoped Polynomial

def relation (n : ℤ) : ℤ[X] := X^2-C n*X
private theorem factor (n : ℤ) : relation n=X*(X-C n) := by unfold relation;ring
theorem monic (n : ℤ) : (relation n).Monic := by rw [factor]; exact monic_X.mul (monic_X_sub_C n)
theorem degree (n : ℤ) : (relation n).natDegree=2 := by rw [factor,natDegree_mul X_ne_zero (X_sub_C_ne_zero n),natDegree_X,natDegree_X_sub_C]

private def quotientStandard (n : ℤ) : Standard (AdjoinRoot.root (relation n)) := by
  let PB := AdjoinRoot.powerBasis' (monic n)
  let b : Basis (Fin 2) ℤ (AdjoinRoot (relation n)) := PB.basis.reindex (finCongr (degree n))
  have basis_value (i : Fin 2) : b i=(AdjoinRoot.root (relation n))^i.val := by
    simp only [b,Basis.reindex_apply,PB.basis_eq_pow]
    rfl
  let c := b.equivFun.toAddEquiv.trans (LinearEquiv.finTwoArrow ℤ ℤ).toAddEquiv
  refine ⟨c,?_,?_⟩
  · have e : 1=b 0 := by rw [basis_value];rfl
    rw [e]
    change (b.equivFun (b 0) 0,b.equivFun (b 0) 1)=(1,0)
    simp
  · have e : AdjoinRoot.root (relation n)=b 1 := by rw [basis_value];simp
    rw [e]
    change (b.equivFun (b 1) 0,b.equivFun (b 1) 1)=(0,1)
    simp

private theorem quotientSquare (n : ℤ) : let z := AdjoinRoot.root (relation n); z*z=n • z := by
  dsimp only
  have root := AdjoinRoot.eval₂_root (relation n)
  change (X^2-C n*X).eval₂ (AdjoinRoot.of (relation n)) (AdjoinRoot.root (relation n))=0 at root
  simp only [eval₂_sub,eval₂_X,eval₂_mul,eval₂_C,sub_eq_zero,pow_two] at root
  simpa [zsmul_eq_mul] using root

private theorem expand {R : Type} [Ring R] {z : R} (B : Standard z) (x : R) :
    x=(B.chart x).1 • (1:R)+(B.chart x).2 • z := by
  apply B.chart.injective
  rw [map_add,map_zsmul,map_zsmul,B.unit,B.root]
  apply Prod.ext <;> simp

def product (n : ℤ) (a b : ℤ×ℤ) := (a.1*b.1,a.1*b.2+a.2*b.1+n*a.2*b.2)

theorem chart_product {R : Type} [Ring R] {z : R} (B : Standard z) (n : ℤ) (squared : z*z=n • z)
    (x y : R) : B.chart (x*y)=product n (B.chart x) (B.chart y) := by
  calc _ = B.chart (((B.chart x).1 • (1:R)+(B.chart x).2 • z)*((B.chart y).1 • (1:R)+(B.chart y).2 • z)) :=
          congrArg B.chart (congrArg₂ (·*·) (expand B x) (expand B y))
       _ = _ := by
         simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,squared,map_add,map_zsmul,B.unit,B.root]
         apply Prod.ext <;> simp [product] <;> ring

def standardEquiv {R T : Type} [Ring R] [Ring T] {z : R} {t : T} (P : Standard z) (Q : Standard t)
    (n : ℤ) (h : z*z=n • z) (g : t*t=n • t) : R ≃+* T where
  __ := P.chart.trans Q.chart.symm
  map_mul' a b := by
    apply Q.chart.injective
    change Q.chart (Q.chart.symm (P.chart (a*b))) = Q.chart (Q.chart.symm (P.chart a)*Q.chart.symm (P.chart b))
    rw [Q.chart.apply_symm_apply,chart_product P n h,chart_product Q n g,Q.chart.apply_symm_apply,Q.chart.apply_symm_apply]

/-- An actual ring equivalence with the polynomial quotient by z²−nz,
and the image of the original foam composite. -/
theorem quotient_order {R : Type} [Ring R] (b : Basis (Fin 2) ℤ R) (z : R) (n : ℤ)
    (large : 2≤n) (h : z*z=n • z) (primitive : Primitive z) :
    ∃ E : R ≃+* AdjoinRoot (relation n), E z=AdjoinRoot.root (relation n) := by
  obtain ⟨B⟩ := standard_basis b z n large h primitive
  let Q := quotientStandard n
  refine ⟨standardEquiv B Q n h (quotientSquare n),?_⟩
  apply Q.chart.injective
  change Q.chart (Q.chart.symm (B.chart z))=_
  rw [Q.chart.apply_symm_apply,B.root,Q.root]

end MuThree.Application.Orders
