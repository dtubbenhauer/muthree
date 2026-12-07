import MuThree.HoneycombColoringFiber
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

noncomputable section
namespace MuThree.Application.Colors
open Honeycomb Honeycomb.Patches

private def word (p : LocalColoring) : {w // w∈flower} :=
  ⟨around (reduce ∘ p.val),(full_restriction p.val p.property).1⟩

private theorem word_bij : Function.Bijective word := by
  constructor
  · intro p q h
    have same := congrArg Subtype.val h
    obtain ⟨v,⟨_,_⟩,only⟩ := (full_flower_census.2.2 _).mp (word q).property
    exact Subtype.ext ((only _ p.property same).trans (only _ q.property rfl).symm)
  · rintro ⟨w,hw⟩
    obtain ⟨v,⟨fit,id⟩,_⟩ := (full_flower_census.2.2 _).mp hw
    exact ⟨⟨v,fit⟩,Subtype.ext id⟩

def localEquiv : LocalColoring ≃ Fin 21 :=
  (Equiv.ofBijective word word_bij).trans
    ((full_flower_census.2.1.getEquiv flower).symm.trans (finCongr full_flower_census.1))
noncomputable instance : Fintype LocalColoring := Fintype.ofEquiv _ localEquiv.symm
theorem local_card : Fintype.card LocalColoring=21 := by simpa using Fintype.card_congr localEquiv

/-- Fix the two colors on the boundary of each of the six reduced arcs.
Each arc is indexed by its original petal, with a left and a right port. -/
def ArcFiber (c : Color) := {g : Fin 6 → Color // ∀ p : Terminal, g p.1=c+legColor p.1}
instance (c : Color) : Unique (ArcFiber c) where
  default := ⟨fun i => c+legColor i,fun _ => rfl⟩
  uniq x := Subtype.ext (funext fun i => x.property (i,false))

def diskEquiv {r L} (hl : 8*r+2≤L) : DiskFiber r L ≃ (Grid r → LocalColoring) :=
  ⟨restrict hl,put,put_get hl,get_put hl⟩

/-- Holding the exterior fixed, retain the web in the disks in U and
replace all the others by the six local arcs. -/
def CutFiber {I : Type} [DecidableEq I] (c : I → Color) (U : Finset I) :=
  ∀ i, if i∈U then LocalColoring else ArcFiber (c i)

def cutEquiv {I : Type} [DecidableEq I] (c : I → Color) (U : Finset I) :
    CutFiber c U ≃ (U → LocalColoring) where
  toFun w i := cast (if_pos i.property) (w i)
  invFun w i := if h : i∈U then cast (if_pos h).symm (w ⟨i,h⟩) else cast (if_neg h).symm default
  left_inv w := by
    funext i
    split_ifs with hi
    · simp [hi]
    · haveI : Subsingleton (if i∈U then LocalColoring else ArcFiber (c i)) := by rw [if_neg hi]; infer_instance
      exact Subsingleton.elim _ _
  right_inv w := by funext i; simp [i.property]

theorem partial_color_count {I : Type} [DecidableEq I] (c : I → Color) (U : Finset I) :
    let F := Fintype.ofEquiv _ (cutEquiv c U).symm
    @Fintype.card _ F=21^U.card := by
  letI := Fintype.ofEquiv _ (cutEquiv c U).symm
  calc Fintype.card (CutFiber c U)=Fintype.card (U → LocalColoring) := Fintype.card_congr (cutEquiv c U)
       _=_ := by simp [local_card]

end MuThree.Application.Colors
