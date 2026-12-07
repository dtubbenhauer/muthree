import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.Associated
import Mathlib.Data.Nat.Prime.Basic

/-! The finite-free lattice step of Lemma 4C.1. This concerns the matrix
of the actual homogeneous integral map in integral bases; no integral
isomorphism or Smith invariants are assumed. -/
namespace MuThree.Application

theorem unit_from_all_residue_fields (z : ℤ)
    (all : ∀ p : ℕ, p.Prime → (z : ZMod p)≠0) : IsUnit z := by
  apply Int.isUnit_iff_natAbs_eq.mpr
  by_contra h
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd h
  apply all p hp
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mpr
  exact Int.natAbs_dvd_natAbs.mp (by simpa using d)

theorem integral_matrix_iso_of_fibers {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ)
    (fibers : ∀ p : ℕ, p.Prime → (A.map (Int.castRingHom (ZMod p))).det ≠ 0) :
    IsUnit A := by
  apply (Matrix.isUnit_iff_isUnit_det A).mpr
  apply unit_from_all_residue_fields
  intro p hp
  change (Int.castRingHom (ZMod p)) A.det ≠ 0
  rw [RingHom.map_det]
  exact fibers p hp

end MuThree.Application
