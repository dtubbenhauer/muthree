import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic

/-! Refining a flag in 4D.1 and 4F.1. For a flag bundle the
Leray--Hirsch formula expands Hom maps in natural even tautological classes.
The zeroth class is one; all the others have positive degree. -/
noncomputable section
namespace MuThree.Application.FlagPullback
open CategoryTheory

structure Grades (C : Type) [Category.{0} C] [Preadditive C] where
  part (X Y : C) (degree : ℤ) : AddSubgroup (X ⟶ Y)
  comp_mem {X Y Z : C} (a b : ℤ) (u : X ⟶ Y) (v : Y ⟶ Z)
    (hu : u∈part X Y a) (hv : v∈part Y Z b) : u ≫ v ∈part X Z (a+b)
  id_mem (X : C) : 𝟙 X ∈ part X X 0

variable {C D : Type} [Category.{0} C] [Category.{0} D] [Preadditive C] [Preadditive D]
    (G : Grades C) (H : Grades D) (F : C ⥤ D) [F.Additive]

/-- The Hom version of the flag-bundle formula with its actual natural
cohomology classes. Components are morphisms in the total category
(their shifts are recorded by the graded Hom subgroups). -/
structure LerayHirsch where
  N : ℕ
  degree : Fin (N+1) → ℕ
  unitDeg : degree 0=0
  positive (j : Fin (N+1)) (other : j≠0) : 0<degree j
  classMap : Fin (N+1) → (F ⟶ F)
  unitMap : classMap 0=𝟙 F
  baseDegree {X Y : C} (d : ℤ) (u : X ⟶ Y) (hu : u∈G.part X Y d) : F.map u∈H.part _ _ d
  project {X Y : C} : (F.obj X ⟶ F.obj Y) → (X ⟶ Y)
  project_base {X Y : C} (v : X ⟶ Y) : project (F.map v)=v
  expand {X Y : C} (u : F.obj X ⟶ F.obj Y) (zero : u∈H.part _ _ 0) :
    ∃ a : Fin (N+1) → (X ⟶ Y), (∀j,a j∈G.part X Y (-(degree j:ℤ))) ∧
      u=∑j,F.map (a j) ≫ (classMap j).app Y

variable {O : Type} [CommRing O] [Linear O C] [Linear O D] [F.Linear O]

def composites (G : Grades C) (X Y : C) : Set O :=
  {r | ∃a : X ⟶ Y, ∃b : Y ⟶ X, a∈G.part _ _ 0 ∧ b∈G.part _ _ 0 ∧ a ≫ b = r • 𝟙 X}

/-- For a smooth lower Schubert closure its shifted constant sheaf A has no
negative self-Homs. All positive-class terms die in every degree-zero
composite through a second object, even if mixed negative Homs exist. -/
theorem ideal {X Y : C} (L : LerayHirsch G H F)
    (negative : ∀ d : ℤ, d<0 → ∀ a∈G.part X X d, a=0)
    :
    Ideal.span (composites (O:=O) H (F.obj X) (F.obj Y))=Ideal.span (composites (O:=O) G X Y) := by
  congr 1
  ext r
  constructor
  · rintro ⟨u,v,hu,hv,total⟩
    obtain ⟨a,ha,equ⟩ := L.expand u hu
    obtain ⟨b,hb,eqv⟩ := L.expand v hv
    have term (j k : Fin (L.N+1)) :
        (F.map (a j) ≫ (L.classMap j).app Y) ≫ F.map (b k) ≫ (L.classMap k).app X =
          F.map (a j ≫ b k) ≫ (L.classMap j).app X ≫ (L.classMap k).app X := by
      simp only [Category.assoc,F.map_comp]
      rw [(L.classMap j).naturality_assoc (b k)]
    have vanish (j k : Fin (L.N+1)) (off : j≠0 ∨ k≠0) : a j ≫ b k=0 := by
      apply negative _ _ _ (G.comp_mem _ _ _ _ (ha j) (hb k))
      rcases off with off|off <;> have positive := L.positive _ off <;> omega
    have pair : u ≫ v=F.map (a 0 ≫ b 0) := by
      rw [equ,eqv,Preadditive.sum_comp]
      simp_rw [Preadditive.comp_sum,term]
      rw [Finset.sum_eq_single 0,Finset.sum_eq_single 0]
      · simp [L.unitMap]
      · intro k _ different
        simp [vanish 0 k (Or.inr different)]
      · simp
      · intro j _ different
        simp [vanish j _ (Or.inl different)]
      · simp
    refine ⟨a 0,b 0,by simpa [L.unitDeg] using ha 0,by simpa [L.unitDeg] using hb 0,?_⟩
    calc
      _ = L.project (F.map (a 0 ≫ b 0)) := (L.project_base _).symm
      _ = L.project (F.map (r • 𝟙 X)) := by rw [←pair,total,F.map_smul,F.map_id]
      _ = _ := L.project_base _
  · rintro ⟨a,b,ha,hb,eqn⟩
    exact ⟨F.map a,F.map b,L.baseDegree _ _ ha,L.baseDegree _ _ hb,by rw [←F.map_comp,eqn,F.map_smul,F.map_id]⟩

end MuThree.Application.FlagPullback
