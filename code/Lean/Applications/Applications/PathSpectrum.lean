import Applications.RealRates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Algebra.BigOperators.Fin

/-! The fixed-height inequality displayed inside the proof of 7C.4.
The index i denotes the height i-h, from -h to h. The squared norm of
the central sine eigenvector is computed, then Cauchy–Schwarz gives the
lower bound on every even central entry of the actual path matrix. -/
noncomputable section
namespace MuThree.Application.PathSpectrum
open MuThree.Affine.Walks
open scoped BigOperators Matrix

abbrev Index (h : ℕ) := Fin (2*h+1)
def angle (h : ℕ) : ℝ := Real.pi / (2*h+2)
def gamma (h : ℕ) := 2*Real.cos (angle h)
def sine (h i : ℕ) := Real.sin (((i:ℝ)+1)*angle h)
def adj (h : ℕ) : Matrix (Index h) (Index h) ℝ := fun i j =>
  (if j.val=i.val+1 then 1 else 0) + (if i.val=j.val+1 then 1 else 0)

def middle (h : ℕ) : Index h := ⟨h,by omega⟩

theorem half_period (h : ℕ) : ((h:ℝ)+1)*angle h=Real.pi/2 := by
  unfold angle
  field_simp; ring

theorem center (h : ℕ) : sine h h=1 := by rw [sine,half_period,Real.sin_pi_div_two]

theorem sine_norm (h : ℕ) : (∑i : Index h,(sine h i.val)^2)=(h:ℝ)+1 := by
  have pair (i : ℕ) : (sine h i)^2+(sine h (h+1+i))^2=1 := by
    have add : (((h+1+i:ℕ):ℝ)+1)*angle h=((i:ℝ)+1)*angle h+Real.pi/2 := by
      push_cast
      linarith [half_period h]
    rw [sine,sine,add,Real.sin_add]
    simp [Real.sin_sq_add_cos_sq]
  rw [Fin.sum_univ_eq_sum_range (fun i => (sine h i)^2)]
  rw [show 2*h+1=h+1+h by omega,Finset.sum_range_add,Finset.sum_range_succ,center,one_pow]
  calc
    _ = (∑i∈Finset.range h,((sine h i)^2+(sine h (h+1+i))^2))+1 := by rw [Finset.sum_add_distrib]; ring
    _ = _ := by simp [pair]

theorem neighbor_sum (h : ℕ) (g : Index h→ℝ) (i : Index h) :
    ((adj h) *ᵥ g) i =
      (if hi : i.val+1<2*h+1 then g ⟨i.val+1,hi⟩ else 0) +
      (if low : 0 < i.val then g ⟨i.val-1,by have := i.isLt; omega⟩ else 0) := by
  classical
  change (∑j : Index h,(adj h i j)*(g j))=_
  simp only [adj,add_mul,Finset.sum_add_distrib,ite_mul,one_mul,zero_mul]
  congr 1
  · split
    · rename_i hi
      have eqn (j : Index h) : j.val=i.val+1 ↔ j=⟨i.val+1,hi⟩ := ⟨fun e=>Fin.ext e,fun e=>congrArg Fin.val e⟩
      simp [eqn]
    · rename_i hi
      have diff (j : Index h) : j.val≠i.val+1 := by have := j.isLt; omega
      simp [diff]
  · split
    · rename_i low
      let x : Index h := ⟨i.val-1,by have := i.isLt; omega⟩
      have eqn (j : Index h) : i.val=j.val+1 ↔ j=x := by
        change i.val=j.val+1 ↔ j=⟨i.val-1,_⟩
        rw [Fin.ext_iff]
        change i.val=j.val+1 ↔ j.val=i.val-1
        omega
      simp [eqn,x]
    · rename_i low
      have diff (j : Index h) : i.val≠j.val+1 := by omega
      simp [diff]

theorem eigen (h : ℕ) :
    adj h *ᵥ (fun i=>sine h i.val) = fun i => gamma h*sine h i.val := by
  ext i
  rw [neighbor_sum]
  let z := ((i.val:ℝ)+1)*angle h
  have plus : (if hi : i.val+1<2*h+1 then sine h (⟨i.val+1,hi⟩ : Index h).val else 0) =
      Real.sin (z+angle h) := by
    split
    · simp only [sine,Nat.cast_add,Nat.cast_one,z]; congr 1; ring
    · rename_i hi
      have id : i.val=2*h := by have := i.isLt; omega
      have atEnd : z+angle h=Real.pi := by
        dsimp [z]; rw [id]; push_cast
        linarith [half_period h]
      simp [atEnd]
  have minus : (if low : 0 < i.val then sine h (i.val-1) else 0)=Real.sin (z-angle h) := by
    split
    · rename_i low
      rw [sine,Nat.cast_sub low,Nat.cast_one]
      dsimp [z]; congr 1; ring
    · rename_i low
      have zero : i.val=0 := by omega
      simp [z,zero]
  rw [plus,minus,Real.sin_add,Real.sin_sub]
  unfold sine gamma
  dsimp [z]
  ring

private theorem pow_eigen (h k : ℕ) :
    adj h ^k *ᵥ (fun i=>sine h i.val) = fun i => gamma h^k*sine h i.val := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',←Matrix.mulVec_mulVec,ih]
    change adj h *ᵥ ((gamma h^k) • fun i : Index h=>sine h i.val) = _
    rw [Matrix.mulVec_smul,eigen]
    ext i
    simp [pow_succ,mul_assoc]

theorem central_bound (h k : ℕ) : gamma h^(2*k) ≤ (h+1:ℕ)*((adj h)^(2*k)) (middle h) (middle h) := by
  classical
  have sym : (adj h).IsSymm := by
    ext i j; change adj h j i=adj h i j
    simp [adj,add_comm]
  have pw := sym.pow k
  let a := fun i : Index h=> (adj h^k) (middle h) i
  have eig := congrFun (pow_eigen h k) (middle h)
  change (∑i : Index h,a i*sine h i.val)=gamma h^k*sine h h at eig
  rw [center,mul_one] at eig
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun i=>sine h i.val)
  rw [eig,sine_norm] at cs
  have diag : (∑i : Index h,a i^2)=((adj h)^(2*k)) (middle h) (middle h) := by
    rw [show 2*k=k+k by omega,pow_add,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [show (adj h^k) i (middle h)=(adj h^k) (middle h) i from pw.apply _ _]
    exact pow_two _
  rw [diag] at cs
  push_cast
  rw [show gamma h^(2*k)=(gamma h^k)^2 by rw [←pow_mul]; congr 1; omega,mul_comm ((h:ℝ)+1)]
  exact cs

end MuThree.Application.PathSpectrum
