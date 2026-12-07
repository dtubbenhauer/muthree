import Applications.WebCoefficientBound
import Mathlib.Data.Nat.Lattice

/-! Lemma 5B.1. The maximum is the greatest attained coefficient among
all the eligible non-elliptic webs for the given choice of signs. -/
noncomputable section
namespace MuThree.Application.WebDiskoid
open CategoryTheory Honeycomb Honeycomb.Patches Multiplicity DeformedFlower SmallWebs
open Polynomial HoneycombExpansion

/-- Boundary coordinates coming directly from the sides of the hexagonal
crop. A negative side contributes its original leg or the two positive
children of the fork; the other three sides each contribute one port.
Disk.port, Disk.complete and Disk.port_distinct identify these coordinates. -/
abbrev AxialPort (L : ℕ) (forked : Bool) :=
  (Fin 3 × Fin (L+1)) ⊕ ((Fin 3 × Fin (L+1)) × Fin (if forked then 2 else 1))

def axialNegative (L : ℕ) (forked : Bool) : AxialPort L forked → Bool
  | .inl _ => false
  | .inr _ => !forked

theorem axial_port_number (L : ℕ) (pos : Bool) :
    Fintype.card (AxialPort L pos)=boundary L pos := by
  cases pos <;> simp [AxialPort,boundary] <;> omega

variable {K C Label : Type} [Field K] [CharZero K] [Category C] [Preadditive C] [Linear K C]

/-- The ordinary spider/Krull–Schmidt interpretation assigns its
categorification to every non-elliptic web in dual-disk coordinates.
An index may occur more than once for different planar placements. -/
structure Catalogue (K C Label : Type) [Field K] [Category C] [Preadditive C] [Linear K C] where
  Picture : Type
  dual : Picture → Web
  evaluation (i : Picture) : Categorification K C Label (dual i)

def spectrum (T : Catalogue K C Label) (budget : ℕ) (positive : Bool) : Set ℕ :=
  {v | ∃ i : T.Picture, (T.dual i).legs ≤ budget ∧ (positive=true → (T.dual i).allPositive) ∧
    ∃ l s, v=(T.evaluation i).coefficient l s}

def maximum (T : Catalogue K C Label) (budget : ℕ) (positive : Bool) :=
  sSup (spectrum T budget positive)

theorem upper (T : Catalogue K C Label) (abh : ABH) (budget : ℕ) (positive : Bool) :
    ∀v∈spectrum T budget positive,v≤2^(4*budget^2) := by
  rintro _ ⟨i,legs,_,l,s,rfl⟩
  exact all_coefficients abh _ _ _ legs l s

variable {A B R : Type} [Ring A] [Algebra K A] [Algebra K[X] A] [Fintype B] [Ring R]
variable [DecidableEq Label]

/-- Identifying two presentations of one drawn web uses only its boundary
darts with their signs and the identification of the *same* graded
canonical coordinates in the ordinary spider and its categorification.
There is no coefficient value or bound in these change-of-coordinates data. -/
structure SameDiagram (T : Catalogue K C Label) (L : ℕ) (positive : Bool)
    (D : GradedWeb R Label C (vertices L positive) (boundary L positive)) where
  picture : T.Picture
  ports : (T.dual picture).Port ≃ AxialPort L positive
  sign (i) : (T.dual picture).negative i=axialNegative L positive (ports i)
  coordinate (l s) : (T.evaluation picture).coefficient l s=D.coefficient l s

/-- Explicit asymptotic constants, and a proof that the supremum in
the statement is an attained maximum, for either boundary convention. -/
theorem sharp (T : Catalogue K C Label) (abh : ABH) (budget : ℕ)
    (large : 18*(8192*66+1)≤budget) (positive : Bool) (F : FoamInterpretation)
    (H : Composition K F) (G : Exterior (I:=Hex (radius budget)) F H)
    (E : LocalEvaluation (radius budget) positive F H G A) (basis : _root_.Basis B K[X] A)
    (reduce : A →+* R) (fiber : ∀z, reduce z=0 → ∀i,(basis.repr z i).coeff 0=0)
    (D : GradedWeb R Label C (vertices (radius budget) positive) (boundary (radius budget) positive))
    (coordinates : SameDiagram T (radius budget) positive D) :
    IsGreatest (spectrum T budget positive) (maximum T budget positive) ∧
    2^(budget^2/165888) ≤ maximum T budget positive ∧ maximum T budget positive≤2^(4*budget^2) := by
  obtain ⟨legs,l,s,low⟩ := budgeted_honeycomb budget large positive F H G E basis reduce fiber D
  have nlegs : (T.dual coordinates.picture).legs=boundary (radius budget) positive :=
    (Fintype.card_congr coordinates.ports).trans (axial_port_number _ _)
  have actual : D.coefficient l s ∈ spectrum T budget positive := by
    refine ⟨coordinates.picture,nlegs.le.trans legs,?_,l,s,(coordinates.coordinate l s).symm⟩
    rintro rfl i
    rw [coordinates.sign]
    cases coordinates.ports i <;> rfl
  have inh : (spectrum T budget positive).Nonempty := ⟨_,actual⟩
  have bound : BddAbove (spectrum T budget positive) := ⟨_,upper T abh budget positive⟩
  have seen : maximum T budget positive ∈ spectrum T budget positive := Nat.sSup_mem inh bound
  exact ⟨⟨seen,fun _ h => le_csSup bound h⟩,low.trans (le_csSup bound actual),
    upper T abh budget positive _ seen⟩

end MuThree.Application.WebDiskoid
