import Applications.OrdinaryExpansion
import MuThree.OrdinaryLadder
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic

namespace MuThree.PositiveExpansion

open scoped MatrixGroups
open Matrix

def upper (R : Type*) [CommRing R] : SL(2,R) :=
  ⟨!![1,1;0,1],by simp [Matrix.det_fin_two_of]⟩

def lower (R : Type*) [CommRing R] : SL(2,R) :=
  ⟨!![1,0;1,1],by simp [Matrix.det_fin_two_of]⟩

def goal (R : Type*) [CommRing R] (h : Nat) : SL(2,R) :=
  ⟨!![(h:R),-1;1,0],by simp [Matrix.det_fin_two_of]⟩

private def pairAction {R : Type*} [CommRing R] (v : R×R) (A : SL(2,R)) : R×R :=
  (v.1*A 0 0+v.2*A 1 0,v.1*A 0 1+v.2*A 1 1)

private theorem act_mul {R : Type*} [CommRing R] (v : R×R) (A B : SL(2,R)) :
    pairAction v (A*B)=pairAction (pairAction v A) B := by
  change (_,_) = (_, _)
  simp [pairAction,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
  constructor <;> ring

private theorem act_upper {R : Type*} [CommRing R] (x y : R) :
    pairAction (x,y) (upper R)=(x,x+y) := by simp [pairAction,upper]

private theorem act_lower {R : Type*} [CommRing R] (x y : R) :
    pairAction (x,y) (lower R)=(x+y,y) := by simp [pairAction,lower]

private theorem act_word {R : Type*} [CommRing R] (w : List Bool) (x y : Nat) :
    pairAction ((x:R),(y:R)) (evaluate (upper R) (lower R) w)=
      (↑(w.foldl Ladder.rung (x,y)).1,↑(w.foldl Ladder.rung (x,y)).2) := by
  induction w generalizing x y with
  | nil => simp [evaluate,pairAction]
  | cons b bs ih =>
    cases b
    · simp only [evaluate,Bool.false_eq_true,if_false,act_mul,act_lower,List.foldl_cons,Ladder.rung]
      simpa using ih (x+y) y
    · simp only [evaluate,if_true,act_mul,act_upper,List.foldl_cons,Ladder.rung]
      simpa using ih x (x+y)

theorem ladder_cast (R : Type*) [CommRing R] (w : List Bool) :
    (Ladder.value true w false:R)=(upper R^2*evaluate (upper R) (lower R) w*lower R^2) 0 0 := by
  let A := upper R^2*evaluate (upper R) (lower R) w*lower R^2
  have e : (A 0 0 : R)=(pairAction (1,0) A).1 := by simp [pairAction]
  rw [e]
  dsimp only [A]
  rw [act_mul,act_mul,pow_two,act_mul,act_upper,act_upper]
  norm_num only at *
  have folded := act_word (R:=R) w 1 2
  norm_num only [Nat.cast_one,Nat.cast_ofNat] at folded
  rw [folded,pow_two,act_mul,act_lower,act_lower]
  simp [Ladder.value,Ladder.initial,Ladder.finish]
  ring

/-- Selberg congruence expansion in symmetric edge-boundary formulation.
Its uniformity concerns the ordinary generators and their inverses at
every modulus. Positive diameter and the valuation data are deductions. -/
def SelbergExpansion : Prop :=
  ∃B : Nat, 0<B ∧ ∀(n : Nat) [NeZero n], 2≤n → Expands (upper (ZMod n)) (lower (ZMod n)) B

private theorem order_bound (L : Nat) [NeZero L] :
    Fintype.card (SL(2,ZMod L))≤L^4 := by
  have bound := Fintype.card_le_of_injective (fun x : SL(2,ZMod L)=>x.val) Subtype.val_injective
  change Fintype.card (SL(2,ZMod L)) ≤ Fintype.card (Fin 2→Fin 2→ZMod L) at bound
  simpa [Fintype.card_fun,←pow_mul] using bound

def modulus (h : Nat) := h*∏ p ∈ h.primeFactors,p

private theorem mod_bound (h : Nat) (pos : 0<h) : h≤modulus h ∧ modulus h≤h^2 := by
  have nonzero : 0<∏p∈h.primeFactors,p := Finset.prod_pos (fun p hp=>(Nat.prime_of_mem_primeFactors hp).pos)
  have low := Nat.le_mul_of_pos_right h nonzero
  have top := Nat.le_of_dvd pos (Nat.prod_primeFactors_dvd h)
  exact ⟨low,by simpa [modulus,pow_two] using Nat.mul_le_mul_left h top⟩

private theorem valuations (h z : Nat) (hz : 0<h) (same : z ≡ h [MOD modulus h]) (p : Nat)
    (prime : p.Prime) (div : p∣h) : z.factorization p=h.factorization p := by
  let v := h.factorization p
  have powDiv : p^v∣h := (prime.pow_dvd_iff_le_factorization hz.ne').mpr (le_refl _)
  have factor : p∣∏q∈h.primeFactors,q :=
    Finset.dvd_prod_of_mem (fun q=>q) (Nat.mem_primeFactors.mpr ⟨prime,div,hz.ne'⟩)
  have higher : p^(v+1)∣modulus h := by rw [pow_succ];exact Nat.mul_dvd_mul powDiv factor
  have lower : p^v∣modulus h := dvd_trans (dvd_mul_right _ _) (by simpa [pow_succ] using higher)
  have yes := (same.dvd_iff lower).mpr powDiv
  have no : ¬ p^(v+1)∣z := fun e=>Nat.pow_succ_factorization_not_dvd hz.ne' prime ((same.dvd_iff higher).mp e)
  have nz : z≠0 := fun eq=>no (eq ▸ dvd_zero _)
  have first := (prime.pow_dvd_iff_le_factorization nz).mp yes
  have second : ¬v+1≤z.factorization p := fun le=>no ((prime.pow_dvd_iff_le_factorization nz).mpr le)
  change _=v
  omega

/-- The complete arithmetic assertion of Lemma 3F.3, for the scalar of the
actual positive ladder word with top/bottom end marks. The flower number
is word length plus three. -/
theorem prescribed_valuations (expansion : SelbergExpansion) :
    ∃C : Nat, ∀h≥2,∃w : List Bool, w.length+3≤C*(h.log2+1) ∧
      ∀p : Nat,p.Prime → p∣h → (Ladder.value true w false).factorization p=h.factorization p := by
  obtain ⟨B,pos,theoremAt⟩ := expansion
  refine ⟨64*B+3,?_⟩
  intro h hh
  let L := modulus h
  have ⟨hL,cap⟩ := mod_bound h (by omega)
  have atLeast : 2≤L := le_trans hh hL
  letI : NeZero L := ⟨by omega⟩
  let R := ZMod L
  let U := upper R
  let D := lower R
  let target := (U^2)⁻¹*goal R h*(D^2)⁻¹
  have bits : h<2^(h.log2+1) := (Nat.log2_lt (by omega)).mp (by omega)
  have card : Fintype.card (SL(2,R))<2^(8*(h.log2+1)) := by
    have grows := Nat.pow_le_pow_left cap 4
    have strict := Nat.pow_lt_pow_left (n:=8) bits (by decide)
    have n := order_bound L
    rw [←pow_mul] at grows strict
    norm_num at grows
    exact lt_of_le_of_lt (le_trans n grows) (by simpa [Nat.mul_comm] using strict)
  obtain ⟨w,short,rep⟩ := positive_diameter U D target B (8*(h.log2+1)) pos (theoremAt L atLeast) card
  have x : U^2*evaluate U D w*D^2=goal R h := by rw [rep];dsimp [target];group
  have congruence : (Ladder.value true w false:R)=(h:R) := by
    rw [ladder_cast]
    change (U^2*evaluate U D w*D^2) 0 0=_
    rw [x];rfl
  refine ⟨w,?_,?_⟩
  · have regroup : 2*(4*B*(8*(h.log2+1)))=(64*B)*(h.log2+1) := by ring
    rw [regroup] at short
    rw [Nat.add_mul];omega
  · intro p prime div
    exact valuations h _ (by omega) ((ZMod.natCast_eq_natCast_iff _ _ L).mp congruence) p prime div

end MuThree.PositiveExpansion
