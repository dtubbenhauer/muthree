import MuThree.HoneycombPacking
import MuThree.Order

/-! The fixed exterior in §5A. Work in the basis of the actual local
coloring space. The two arrows through the one-dimensional matching give
a matrix u_i v_j. We do not need to choose any eigenbasis for it. -/
namespace MuThree.Honeycomb
open Lean.Grind

abbrev Local := Fin 21
abbrev ColorMatrix (F : Type) := Local → Local → F

def identityEntry [Zero F] [One F] (i j : Local) : F := if i=j then 1 else 0
def nonzeroEntry [Zero F] (M : I → I → F) := ∃ i j, M i j≠0

def total [Zero F] [Add F] (xs : List F) := xs.foldr (· + ·) 0

private theorem sum_nonzero {F : Type} [Field F] (xs : List Local) (f : Local → F)
    (nz : total (xs.map f) ≠ 0) : ∃ i, f i≠0 := by
  induction xs with
  | nil => contradiction
  | cons i xs ih =>
    by_cases h : f i=0
    · apply ih
      intro z
      apply nz
      change f i + total (xs.map f) = 0
      rw [h,z]; grind
    · exact ⟨i,h⟩

structure FiberRetraction (F : Type) [Field F] where
  inclusion : Local → F
  projection : Local → F
  unit : total ((List.finRange 21).map fun i => inclusion i * projection i) = 1

def project [Field F] (R : FiberRetraction F) (i j : Local) :=
  R.inclusion i * R.projection j

def part [Field F] (R : FiberRetraction F) (retract : Bool) (i j : Local) :=
  if retract then project R i j else identityEntry i j - project R i j

theorem local_survives [Field F] (R : FiberRetraction F) (retract : Bool) :
    nonzeroEntry (part R retract) := by
  cases retract with
  | true =>
    obtain ⟨i,v⟩ := sum_nonzero _ _ (R.unit ▸ (show (1:F)≠0 by grind))
    exact ⟨i,i,v⟩
  | false =>
    apply Classical.byContradiction
    intro no
    have all (i j : Local) : part R false i j=0 := by
      by_cases h : part R false i j=0
      · exact h
      · exact False.elim (no ⟨i,j,h⟩)
    have a := all 0 0
    have b := all 1 1
    have c := all 0 1
    have d := all 1 0
    simp only [part,project,identityEntry,if_false,if_true,reduceCtorEq,
      show (0:Local)≠1 by decide,show (1:Local)≠0 by decide] at a b c d
    have det : (R.inclusion 0*R.projection 0)*(R.inclusion 1*R.projection 1) =
        (R.inclusion 0*R.projection 1)*(R.inclusion 1*R.projection 0) := by grind
    grind

/-- A matrix of the Kronecker product is indexed by one independent
coloring per local disk. The empty product is the identity scalar. -/
def fiberIndex : Nat → Type
  | 0 => Unit
  | k+1 => Local × fiberIndex k

def fiberProduct [Field F] : (choices : List (FiberRetraction F × Bool)) →
    fiberIndex choices.length → fiberIndex choices.length → F
  | [],_,_ => 1
  | (r,b)::rest,i,j => part r b i.1 j.1 * fiberProduct rest i.2 j.2

theorem fixed_exterior_nonzero [Field F] (choices : List (FiberRetraction F × Bool)) :
    nonzeroEntry (fiberProduct choices) := by
  induction choices with
  | nil => exact ⟨(),(),by change (1:F)≠0; grind⟩
  | cons c rest ih =>
    obtain ⟨R,b⟩ := c
    obtain ⟨i,j,h⟩ := local_survives R b
    obtain ⟨s,t,k⟩ := ih
    exact ⟨(i,s),(j,t),by change part R b i j * fiberProduct rest s t ≠ 0; grind⟩

end MuThree.Honeycomb
