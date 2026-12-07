import Applications.FlagIntegralGeometry
import MuThree.BinaryGeometryPairing
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! The p-adic pairing in 4F.1 begins with the same integral, universal-
construction mixed Homs as 1B.1 and 4D.1. These are realized as an actual
ℤ-submodule of all complementary test evaluations before scalar extension. -/
noncomputable section
namespace MuThree.Application.FlagIntegralPairing
open CategoryTheory MuThree.MixedHom MuThree.BinaryGeometry.Pairing FlagIntegralGeometry
open scoped TensorProduct

def tests (P : Presentation) : State P → P.Test → ℤ :=
  Quotient.lift (pair P) (fun _ _ h=>funext h)

theorem test_injective (P : Presentation) : Function.Injective (tests P) := by
  intro x y
  induction x using Quotient.inductionOn with
  | _ a =>
    induction y using Quotient.inductionOn with
    | _ b => exact fun h=>Quotient.sound (congrFun h)

theorem test_scale (P : Presentation) (k : ℤ) (x : State P) :
    tests P (scale P k x)=k • tests P x := by
  induction x using Quotient.inductionOn with
  | _ a => exact funext (pair_dilate P k a)

theorem test_plus (P : Presentation) (x y : State P) :
    tests P (plus P x y)=tests P x+tests P y := by
  induction x using Quotient.inductionOn with
  | _ a =>
    induction y using Quotient.inductionOn with
    | _ b =>
      funext t
      change pair P (a++b) t=pair P a t+pair P b t
      simp [pair,List.sum_append]

def lattice (P : Presentation) : Submodule ℤ (P.Test → ℤ) where
  carrier:=Set.range (tests P)
  zero_mem':=⟨Quotient.mk _ [],rfl⟩
  add_mem':=fun ⟨x,hx⟩ ⟨y,hy⟩=>⟨plus P x y,by rw [test_plus,hx,hy]⟩
  smul_mem':=fun k _ ⟨x,hx⟩=>⟨scale P k x,by rw [test_scale,hx]⟩

def vector (P : Presentation) (x : State P) : lattice P := ⟨tests P x,x,rfl⟩

theorem cast_vector (P : Presentation) (z : ℤ) (x : State P) : vector P (scale P z x)=z • vector P x :=
  Subtype.ext (test_scale P z x)

theorem generated (P : Presentation) (x : State P) (gen : Generates P x) (l : lattice P) :
    ∃ z : ℤ,l=z • vector P x := by
  obtain ⟨v,h⟩:=l.2
  obtain ⟨z,rfl⟩:=gen v
  exact ⟨z,(Subtype.ext h.symm).trans (cast_vector P z x)⟩

variable {O C : Type} [CommRing O] [Category.{0} C] [Preadditive C] [Linear O C]

theorem tensor_generated (P : Presentation) (x : State P) (gen : Generates P x) (z : O ⊗[ℤ] lattice P) :
    ∃r : O,z=r • ((1:O) ⊗ₜ[ℤ] vector P x) := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0,by simp⟩
  | tmul a b =>
    obtain ⟨k,rfl⟩:=generated P x gen b
    refine ⟨(k:O)*a,?_⟩
    rw [←TensorProduct.smul_tmul,TensorProduct.smul_tmul']
    simp
  | add u v h g =>
    obtain ⟨a,rfl⟩:=h
    obtain ⟨b,rfl⟩:=g
    exact ⟨a+b,(add_smul ..).symm⟩

/-- The coefficient-extension isomorphisms for the two free mixed Hom
lattices and compatibility of composition with extension. -/
structure Change (O : Type) [CommRing O] [Linear O C] (F : IntegralPair) (R W : C) where
  inclusion : (O ⊗[ℤ] lattice F.inclusion) ≃ₗ[O] (R⟶W)
  projection : (O ⊗[ℤ] lattice F.projection) ≃ₗ[O] (W⟶R)
  compose (j i) : inclusion (1 ⊗ₜ[ℤ] vector _ i) ≫ projection (1 ⊗ₜ[ℤ] vector _ j) =
    (F.scalar j i:O) • 𝟙 R

/-- Every p-adic pair of maps is accounted for. The sign of the
projection is chosen after the integral comparison, so characteristic two
requires no division by two. -/
theorem normalized {F : IntegralPair} {n : ℕ} {R W : C} (T : Change O F R W)
    {i j} (h : FullAt F i j n) :
    ∃a : R⟶W,∃b : W⟶R,(∀x,∃r : O,x=r • a) ∧ (∀y,∃r : O,y=r • b) ∧ a ≫ b=(n:O) • 𝟙 R := by
  let a:=T.inclusion (1 ⊗ₜ[ℤ] vector _ i)
  let b:=T.projection (1 ⊗ₜ[ℤ] vector _ j)
  have spins (x:R⟶W) : ∃r : O,x=r • a := by
    obtain ⟨r,e⟩:=tensor_generated _ _ h.1 (T.inclusion.symm x)
    exact ⟨r,by simpa [a] using congrArg T.inclusion e⟩
  have spout (y:W⟶R) : ∃r : O,y=r • b := by
    obtain ⟨r,e⟩:=tensor_generated _ _ h.2.1 (T.projection.symm y)
    exact ⟨r,by simpa [b] using congrArg T.projection e⟩
  have pair : a ≫ b=(F.scalar j i:O) • 𝟙 R := T.compose j i
  have sign : F.scalar j i=(n:ℤ) ∨ F.scalar j i= -(n:ℤ) := by have := h.2.2.1;omega
  rcases sign with pos|neg
  · exact ⟨a,b,spins,spout,by simpa [pos] using pair⟩
  · refine ⟨a,-b,spins,?_,?_⟩
    · intro y
      obtain ⟨s,hy⟩:=spout y
      exact ⟨-s,by simpa using hy⟩
    · rw [Preadditive.comp_neg,pair,neg]
      simp

end MuThree.Application.FlagIntegralPairing
