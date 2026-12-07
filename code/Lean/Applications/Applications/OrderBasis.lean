import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Tactic

/-! Integral rank-two rigidity in §§3E,3G. Choose a unimodular
complement to the primitive composite. Associativity and the unit force
the complementary coordinate of 1 to divide 1. -/
noncomputable section
namespace MuThree.Application.Orders

variable {A : Type} [AddCommGroup A]

def Primitive (z : A) := ∀ k : ℤ, ∀ x : A, z=k • x → k.natAbs=1

private def rotate (x y u v : ℤ) (h : x*u+y*v=1) : (ℤ×ℤ) ≃+ (ℤ×ℤ) where
  toFun p := (u*p.1+v*p.2, -y*p.1+x*p.2)
  invFun p := (x*p.1-v*p.2, y*p.1+u*p.2)
  left_inv p := by obtain ⟨a,b⟩ := p; apply Prod.ext <;> dsimp <;> first | linear_combination a*h | linear_combination b*h
  right_inv p := by obtain ⟨a,b⟩ := p; apply Prod.ext <;> dsimp <;> first | linear_combination a*h | linear_combination b*h
  map_add' p q := by apply Prod.ext <;> dsimp <;> ring

theorem primitive_chart (b : Basis (Fin 2) ℤ A) (z : A) (prim : Primitive z) :
    ∃ e : A ≃+ ℤ×ℤ, e z=(1,0) := by
  let c := b.equivFun.toAddEquiv.trans ((LinearEquiv.finTwoArrow ℤ ℤ).toAddEquiv)
  let x := (c z).1
  let y := (c z).2
  obtain ⟨u,hu⟩ := Int.gcd_dvd_left x y
  obtain ⟨v,hv⟩ := Int.gcd_dvd_right x y
  have same : z=(Int.gcd x y:ℤ) • c.symm (u,v) := by
    apply c.injective
    rw [map_zsmul,AddEquiv.apply_symm_apply]
    exact Prod.ext hu hv
  have cop := prim _ _ same
  have one : Int.gcd x y=1 := by simpa using cop
  have bez := Int.gcd_eq_gcd_ab x y
  rw [one] at bez
  refine ⟨c.trans (rotate x y (Int.gcdA x y) (Int.gcdB x y) bez.symm),?_⟩
  change (Int.gcdA x y*x+Int.gcdB x y*y,-y*x+x*y)=(1,0)
  apply Prod.ext <;> dsimp <;> first | linear_combination -bez | ring

private def changeUnit (a b c : ℤ) (h : b*c=1) : (ℤ×ℤ) ≃+ (ℤ×ℤ) where
  toFun p := (c*p.2,p.1-a*(c*p.2))
  invFun p := (a*p.1+p.2,b*p.1)
  left_inv p := by
    obtain ⟨u,v⟩ := p
    apply Prod.ext <;> dsimp
    · ring
    · linear_combination v*h
  right_inv p := by
    obtain ⟨u,v⟩ := p
    apply Prod.ext <;> dsimp
    · linear_combination u*h
    · linear_combination -a*u*h
  map_add' p q := by apply Prod.ext <;> dsimp <;> ring

/-- An honest additive integral basis with prescribed vectors 1,z. -/
structure Standard {R : Type} [Ring R] (z : R) where
  chart : R ≃+ ℤ×ℤ
  unit : chart 1=(1,0)
  root : chart z=(0,1)

theorem standard_basis {R : Type} [Ring R] (basis : Basis (Fin 2) ℤ R)
    (z : R) (n : ℤ) (large : 2≤n) (squared : z*z=n • z) (prim : Primitive z) :
    Nonempty (Standard z) := by
  obtain ⟨v,hz⟩ := primitive_chart basis z prim
  let t := v.symm (0,1)
  have ht : v t=(0,1) := v.apply_symm_apply _
  let a := (v 1).1
  let b := (v 1).2
  let c := (v (t*t)).2
  have unit : (1:R)=a • z+b • t := by
    apply v.injective
    rw [map_add,map_zsmul,map_zsmul,hz,ht]
    apply Prod.ext <;> simp [a,b]
  have rz := congrArg v (congrArg (fun x : R => z*x) unit)
  simp only [mul_one,mul_add,mul_smul_comm,squared,map_add,map_zsmul,hz] at rz
  have ra := congrArg Prod.fst rz
  have rb := congrArg Prod.snd rz
  change (1:ℤ)=a*(n*1)+b*(v (z*t)).1 at ra
  change (0:ℤ)=a*(n*0)+b*(v (z*t)).2 at rb
  have nonzero : b≠0 := by
    intro zero
    have h : a*n=1 := by simpa [zero] using ra.symm
    have divides : n∣1 := ⟨a,(mul_comm n a).trans h |>.symm⟩
    exact (show n.natAbs≠1 by omega) (Nat.eq_one_of_dvd_one (Int.natAbs_dvd_natAbs.mpr divides))
  have vanishes : (v (z*t)).2=0 := by
    apply (mul_eq_zero.mp _).resolve_left nonzero
    simpa using rb.symm
  have rt := congrArg (fun x:R => (v x).2) (congrArg (fun x:R => x*t) unit)
  simp only [one_mul,add_mul,smul_mul_assoc,map_add,map_zsmul,ht] at rt
  change (1:ℤ)=a*(v (z*t)).2 + b*c at rt
  rw [vanishes,mul_zero,zero_add] at rt
  have bc : b*c=1 := rt.symm
  refine ⟨⟨v.trans (changeUnit a b c bc),?_,?_⟩⟩
  · change (c*b,a-a*(c*b))=(1,0)
    rw [mul_comm c b,bc];simp
  · change changeUnit a b c bc (v z)=(0,1)
    rw [hz];simp [changeUnit]

end MuThree.Application.Orders
