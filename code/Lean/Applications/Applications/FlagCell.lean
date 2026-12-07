import Applications.FlagScalar
import Applications.RankOneForm
import Applications.SchubertLocal
import Mathlib.Tactic

/-! The cell calculation of Lemma 4F.1. In characteristic zero the
rank is recovered from the actual composition pairing through the
restricted generic object. Over the valuation ring the cohomological
shifts in the two adjunctions determine the entry ideal. -/
noncomputable section
namespace MuThree.Application.FlagCell
open CategoryTheory LocalForm
open scoped BigOperators

section Generic
variable {K C : Type} [Field K] [Category.{0} C] [Preadditive C] [Linear K C]
variable {S W Z : C}

/-- A nonzero composite through Z would exhibit the closed-cell simple
as a retract of Z. This is the field case of JMW §3.1. -/
theorem through_zero (schur : ∀e : End S, ∃ c : K,e=c • 𝟙 S)
    (noRetract : ¬ ∃ i : S ⟶ Z, ∃ p : Z ⟶ S, i ≫ p=𝟙 S)
    (a : S ⟶ Z) (b : Z ⟶ S) : a ≫ b=0 := by
  obtain ⟨c,hc⟩ := schur (a ≫ b)
  by_cases z : c=0
  · simp [hc,z]
  exact (noRetract ⟨c⁻¹ • a,b,by rw [Linear.smul_comp,hc,smul_smul,inv_mul_cancel₀ z,one_smul]⟩).elim

/-- For a single unshifted generic copy of S, the composition pairing
on *all* maps through W factors through a one-dimensional space. The
generic complement is any object containing no S summand. -/
theorem rank_at_most_one {m n : ℕ} (M : Matrix (Fin m) (Fin n) K)
    (schur : ∀e : End S, ∃ c : K,e=c • 𝟙 S) (alive : 𝟙 S≠0)
    (i : S ⟶ W) (p : W ⟶ S) (j : Z ⟶ W) (q : W ⟶ Z)
    (decompose : p ≫ i + q ≫ j = 𝟙 W)
    (noRetract : ¬ ∃ inc : S ⟶ Z, ∃ pr : Z ⟶ S, inc ≫ pr=𝟙 S)
    (costalk : Fin n → (S ⟶ W)) (stalk : Fin m → (W ⟶ S))
    (pairing : ∀a b, costalk b ≫ stalk a=M a b • 𝟙 S) : M.rank ≤ 1 := by
  choose u hu using fun a => schur (i ≫ stalk a)
  choose v hv using fun b => schur (costalk b ≫ p)
  let U : Matrix (Fin m) (Fin 1) K := Matrix.of (fun a _ => u a)
  let V : Matrix (Fin 1) (Fin n) K := Matrix.of (fun _ b => v b)
  have fact : M=U*V := by
    ext a b
    have other := through_zero schur noRetract (costalk b ≫ q) (j ≫ stalk a)
    have both : M a b • 𝟙 S=(u a*v b) • 𝟙 S := by
      calc
        _ = costalk b ≫ (𝟙 W) ≫ stalk a := by simp [pairing]
        _ = (costalk b ≫ p) ≫ (i ≫ stalk a) + (costalk b ≫ q) ≫ (j ≫ stalk a) := by
          rw [←decompose,Preadditive.add_comp,Preadditive.comp_add]
          simp only [Category.assoc]
        _ = _ := by rw [other,add_zero,hv,hu,Linear.smul_comp,Linear.comp_smul,Category.id_comp,smul_smul,mul_comm]
    have z : (M a b-u a*v b) • 𝟙 S=0 := by rw [sub_smul,both,sub_self]
    have := sub_eq_zero.mp ((smul_eq_zero.mp z).resolve_right alive)
    simpa [U,V,Matrix.mul_apply] using this
  rw [fact]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
end Generic

section Cell
variable {O : Type} [CommRing O] {m n : ℕ}

theorem positive_rank {K : Type} [Field K] (M : Matrix (Fin m) (Fin n) K) (nz : M≠0) : 0<M.rank := by
  by_contra! zero
  have rk : Module.finrank K (LinearMap.range M.mulVecLin)=0 := Nat.eq_zero_of_le_zero zero
  have subs := Module.finrank_zero_iff.mp rk
  letI : Subsingleton (LinearMap.range M.mulVecLin) := subs
  apply nz
  ext i j
  have small := Subsingleton.elim (⟨M.mulVec (Pi.single j 1),Pi.single j 1,rfl⟩ : LinearMap.range M.mulVecLin) 0
  have := congrArg (fun t : LinearMap.range M.mulVecLin => t.val i) small
  simpa using this
end Cell

end MuThree.Application.FlagCell
