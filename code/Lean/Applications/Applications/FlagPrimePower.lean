import Applications.FlagFourF
import Applications.LayeredMain

/-! The quantitative conclusion of 4F.1 for every prime and exponent.
The flag-size bound refers to the actual aligned pair, including sizes 9
and 13. A unit row operation makes the unique entry exactly p^k. -/
noncomputable section
namespace MuThree.Application.FlagPrimePower
open Layered FlagIntegralGeometry SchubertLocal
open scoped TensorProduct

theorem size (H : ∀D,James.Coordinates D) (p k : ℕ) (prime : p.Prime) (hk : 1≤k)
    (A : Aligned H (p^k)) : A.D≤12*k*(p.log2+1) := by
  have le := prime.two_le
  have bits : 1≤p.log2 := (Nat.le_log2 prime.ne_zero).mpr (by simpa using le)
  have min : 2≤p^k := le.trans (Nat.le_pow (by omega))
  have base : 2≤k*(p.log2+1) := by nlinarith
  by_cases two : p^k=2
  · rw [A.smallTwo two];nlinarith
  by_cases three : p^k=3
  · rw [A.smallThree three];nlinarith
  have big : 4≤p^k := by omega
  have upper : p<2^(p.log2+1) := (Nat.log2_lt prime.ne_zero).mp (by omega)
  have pw:=Nat.pow_lt_pow_left upper (show k≠0 by omega)
  rw [←pow_mul,Nat.mul_comm (p.log2+1)] at pw
  have length : (p^k-2).log2<k*(p.log2+1) := (Nat.log2_lt (by omega)).mpr (by omega)
  calc
    A.D≤12*((p^k-2).log2+1) := (A.budget big).trans (Nat.sub_le ..)
    _ ≤12*(k*(p.log2+1)) := Nat.mul_le_mul_left 12 length
    _ = _ := by ring

def scaleRows {R ι : Type} [CommRing R] (u : Rˣ) : (ι→R) ≃ₗ[R] (ι→R) where
  toFun x:=(u:R) • x
  invFun x:=(↑(u⁻¹):R) • x
  left_inv _:=by simp [smul_smul]
  right_inv _:=by simp [smul_smul]
  map_add' _ _:=smul_add .. 
  map_smul' _ _:=smul_comm ..

/-- The diagonal is the power itself, with a simultaneous uniform size
bound. The matrix is the parity costalk-to-stalk map, not an integral
intersection-complex torsion group. -/
theorem exact_entry (H : ∀N,James.Coordinates N) (p k : ℕ) [hp : Fact p.Prime] (hk : 1≤k)
    (A : Aligned H (p^k)) {C : Type} [CategoryTheory.Category.{0} C]
    {B : Fibres A.D p C} (P : ParityMatrix B (triples A.D) A.w (p^k)) :
    A.D≤12*k*(p.log2+1) ∧ ∃ i j,
      ∃Q : (Fin P.rows→ℤ_[p])≃ₗ[ℤ_[p]](Fin P.rows→ℤ_[p]),
      ∃T : (Fin P.cols→ℤ_[p])≃ₗ[ℤ_[p]](Fin P.cols→ℤ_[p]),
      ∀v t,Q (P.M.mulVec v) t=if t=i then (p:ℤ_[p])^k*(T v j) else 0 := by
  refine ⟨size H p k hp.out hk A,?_⟩
  obtain ⟨i,j,d,_,⟨u,assoc⟩,Q,T,eqn⟩:=unique_smith p P
  refine ⟨i,j,Q.trans (scaleRows u),T,?_⟩
  intro v t
  change (u:ℤ_[p])*(Q (P.M.mulVec v) t)=_
  rw [eqn]
  by_cases h:t=i
  · simp only [h,ite_true]
    rw [←mul_assoc,mul_comm (u:ℤ_[p]),assoc,Nat.cast_pow]
  · simp [h]

end MuThree.Application.FlagPrimePower
