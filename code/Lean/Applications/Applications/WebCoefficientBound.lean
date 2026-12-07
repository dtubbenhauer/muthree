import Applications.WebDiskoid
import Applications.HoneycombPhysical
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-! Lemma 5B.1. On the doubled web, after putting v=1, an edge receives
one of three colors, and the determinant tensors have entries 0 or ±1.
The upper bound follows on the actual total endomorphism space. -/
noncomputable section
namespace MuThree.Application.WebDiskoid
open CategoryTheory CategoryTheory.Limits
open scoped BigOperators

variable {K C : Type} [Field K] [Category C] [Preadditive C] [Linear K C]

/-- The split maps for d occurrences of one fixed shifted indecomposable. -/
structure SplitCopies (X Y : C) (d : ℕ) where
  inc : Fin d → (Y ⟶ X)
  proj : Fin d → (X ⟶ Y)
  delta (i j) : inc i ≫ proj j = if i=j then 𝟙 Y else 0
  inhabitedLabel : 𝟙 Y ≠ 0

def matrixUnit {X Y : C} {d} (M : SplitCopies X Y d) (i : Fin d × Fin d) : X ⟶ X :=
  M.proj i.1 ≫ M.inc i.2

private theorem isolate {X Y : C} {d} (M : SplitCopies X Y d) (i j : Fin d × Fin d) :
    M.inc i.1 ≫ matrixUnit M j ≫ M.proj i.2 = if j=i then 𝟙 Y else 0 := by
  rw [matrixUnit,Category.assoc,←Category.assoc (M.inc i.1),M.delta,M.delta]
  by_cases a : i.1=j.1 <;> by_cases b : j.2=i.2
  all_goals simp_all [Prod.ext_iff,eq_comm]

theorem matrix_units_independent {X Y : C} {d} (M : SplitCopies X Y d) :
    LinearIndependent K (matrixUnit M) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c h i
  have e := congrArg (fun z : X ⟶ X => M.inc i.1 ≫ z ≫ M.proj i.2) h
  simp only [Preadditive.sum_comp,Preadditive.comp_sum,Linear.smul_comp,
    Linear.comp_smul,comp_zero,zero_comp,isolate] at e
  simpa [Finset.sum_ite_eq',smul_eq_zero,M.inhabitedLabel] using e

theorem square_in_dimension {X Y : C} {d : ℕ} (M : SplitCopies X Y d)
    [Module.Finite K (X ⟶ X)] : d^2 ≤ Module.finrank K (X ⟶ X) := by
  simpa [pow_two] using (matrix_units_independent (K:=K) M).fintype_card_le_finrank

/-- The two dictionary entries for any web and any label and shift:
multiplicity gives split copies (graded Krull–Schmidt, MPT 5.31), and
the total Hom rank is the value at 1 of the closed ordinary spider
(Khovanov's closed-web rank and boundary bending, manuscript 2B.1).
The latter is evaluated on the two real edge paintings of W. -/
structure Categorification (K C Label : Type) [Field K] [Category C] [Preadditive C] [Linear K C]
    (W : Web) where
  object : C
  shifted : Label → ℤ → C
  coefficient : Label → ℤ → ℕ
  copies (l : Label) (s : ℤ) : SplitCopies object (shifted l s) (coefficient l s)
  finite : Module.Finite K (object ⟶ object)
  closure : (Module.finrank K (object ⟶ object) : ℤ) = doubled W

theorem all_coefficients {Label : Type} (abh : ABH) (W : Web) (D : Categorification K C Label W)
    (b : ℕ) (legs : W.legs ≤ b) (l : Label) (s : ℤ) :
    D.coefficient l s ≤ 2^(4*b^2) := by
  letI := D.finite
  have h := square_in_dimension (K:=K) (D.copies l s)
  have bracket := doubled_bound abh W
  rw [←D.closure,abs_of_nonneg (by positivity)] at bracket
  have upper : Module.finrank K (D.object ⟶ D.object)≤3^(2*W.legs^2) := by exact_mod_cast bracket
  have inc : D.coefficient l s ≤ (D.coefficient l s)^2 := by
    rcases Nat.eq_zero_or_pos (D.coefficient l s) with hz|pos
    · simp [hz]
    · nlinarith
  calc
    _ ≤ 3^(2*W.legs^2) := inc.trans (h.trans upper)
    _ ≤ (2^2)^(2*b^2) := (Nat.pow_le_pow_left (by decide : 3≤2^2) _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left legs 2)))
    _ = _ := by rw [←pow_mul]; congr 1; omega

/-- With a leg budget b use the same value of L for both signs, so the
all-positive budget is respected automatically. -/
def radius (b : ℕ) := b/9-1
theorem budget_radius (b : ℕ) (large : 18*(8192*66+1)≤b) :
    8192*(65+1) ≤ radius b ∧ 9*(radius b+1)≤b ∧ b^2/165888≤(radius b)^2/512 := by
  have hb : b ≤ 18*radius b := by unfold radius; omega
  have sq := Nat.mul_self_le_mul_self hb
  have bound : b^2≤324*(radius b)^2 := by nlinarith
  refine ⟨?_,?_,by omega⟩ <;> unfold radius <;> omega

end MuThree.Application.WebDiskoid

namespace MuThree.Application.HoneycombExpansion
open Honeycomb Honeycomb.Patches Multiplicity DeformedFlower SmallWebs
open Polynomial CategoryTheory
variable {K A B R Label C : Type} [Field K] [CharZero K] [Ring A] [Algebra K A]
variable [Algebra K[X] A] [Fintype B] [Ring R] [DecidableEq Label] [Category C] [Preadditive C]

/-- The lower estimate of §5B.1 at *every* sufficiently large leg budget,
including the positive boundary, with the same exponent constant. -/
theorem budgeted_honeycomb (budget : ℕ) (large : 18*(8192*66+1)≤budget)
    (positive : Bool) (F : FoamInterpretation) (H : Composition K F)
    (G : Exterior (I:=Hex (WebDiskoid.radius budget)) F H)
    (T : LocalEvaluation (WebDiskoid.radius budget) positive F H G A)
    (basis : _root_.Basis B K[X] A)
    (reduce : A →+* R) (fiber : ∀z, reduce z=0 → ∀i,(basis.repr z i).coeff 0=0)
    (D : GradedWeb R Label C (vertices (WebDiskoid.radius budget) positive)
      (boundary (WebDiskoid.radius budget) positive)) :
    boundary (WebDiskoid.radius budget) positive≤budget ∧
    ∃l s, 2^(budget^2/165888)≤D.coefficient l s := by
  obtain ⟨size,ports,rate⟩ := WebDiskoid.budget_radius budget large
  obtain ⟨_,_,_,_,_,_,l,s,coeff⟩ := honeycomb positive F H G T basis reduce fiber D size
  refine ⟨?_,l,s,le_trans (Nat.pow_le_pow_right (by decide) rate) coeff⟩
  cases positive <;> simp only [boundary,Bool.false_eq_true,↓reduceIte] <;> omega

end MuThree.Application.HoneycombExpansion
