import MuThree.OrdinaryRedTransfer
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-! The finite lattice comparison in Example 4H.3, main.tex 2034–2048
and Fig. 28. The 19×19 displayed matrix is transcribed in Speyer,
arXiv:2601.08218v2, §3, immediately before its elementary divisors.
The basis change and both inverse equations are checked over ℤ. -/
namespace MuThree.Application.SpeyerExample
open Matrix
open scoped Matrix BigOperators

def rows (n : ℕ) (a : List (List ℤ)) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j=>(a[i.val]?.getD [])[j.val]?.getD 0

def gram : Matrix (Fin 19) (Fin 19) ℤ := rows _ [
  [-2, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, -2, 0, 1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, -2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, -2, 1, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [0, -1, 0, 1, -2, 0, 2, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, -2, 2, 0, -4, 0, 0, 1, -1, 0, 2, 0, 0, -1, 0, 0, 2],
  [0, 0, 1, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 0, -2, 0, 0, -1, 0, 0, 2, 0, 0, -1],
  [0, 0, 0, 0, 1, 0, -1, 0, 0, 0, -2, 0, 2, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, -1, 0, 2, 0, 0, -1, 2, 0, -4, 0, 0, 2, 0, 0, -1],
  [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, -1, 0, 0, 2, 0, 0, 2, 0, 0, -4, 0, 0, 2],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 2, 0, 0, -1, 0, 0, -1, 0, 0, 2, 0, 0, -4]]

def change : Matrix (Fin 13) (Fin 13) ℤ := rows _ [
  [0, 1, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 1],
  [0, -1, 1, 0, 0, -1, 1, 0, 0, -1, 1, -1, 0],
  [0, 1, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0],
  [0, -1, 1, -1, 1, -1, 1, -1, 1, -1, 0, 0, 0],
  [1, 1, -1, 0, 0, 1, -1, 0, 1, 0, 0, 0, 0],
  [1, 1, -1, 1, -1, 1, -1, 1, 0, 0, 0, 0, 0],
  [0, 1, -1, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def back : Matrix (Fin 13) (Fin 13) ℤ := rows _ [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, -1, -1, 0],
  [0, 0, 0, 0, 0, 0, -1, 1, 1, 0, 0, -1, 0],
  [0, 0, 0, 0, 0, 1, -1, 0, 1, -1, 0, 0, -1],
  [0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, -1],
  [0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0],
  [0, 0, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0],
  [0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- The six completely zero rows and columns, using zero-based indices. -/
def zeroSlots : List (Fin 19) := [5,8,11,14,16,17]
def keep : Fin 13 → Fin 19 := ![0,1,2,3,4,6,7,9,10,12,13,15,18]

def roots : Matrix (Fin 14) (Fin 13) ℤ :=
  fun i j=> (if i.val=j.val then 1 else 0) - (if i.val=j.val+1 then 1 else 0)

def partials : Matrix (Fin 13) (Fin 14) ℤ := fun i j=> if j.val ≤ i.val then 1 else 0
def last : Matrix (Fin 14) (Fin 14) ℤ := fun i _=> if i.val=13 then 1 else 0
def total : Matrix (Fin 1) (Fin 14) ℤ := fun _ _=>1

theorem principal : (∀i,i∈zeroSlots ↔ (∀j,gram i j=0) ∧ (∀j,gram j i=0)) ∧
    Function.Injective keep ∧ (∀v, v∉zeroSlots ↔ ∃i, keep i=v) ∧
    change * back=1 ∧ back * change=1 ∧
    change.transpose * (gram.submatrix keep keep) * change= -(roots.transpose * roots) := by
  native_decide

theorem root_coordinates :
    partials * roots = 1 ∧ roots * partials = 1-last ∧ total * roots=0 := by native_decide

/-- The integer lattice perpendicular to the all-ones vector has the
displayed simple roots as an integral basis, with unique coordinates. -/
theorem orthogonal (x : Fin 14 → ℤ) :
    (∑i,x i)=0 ↔ ∃! c : Fin 13→ℤ, roots *ᵥ c=x := by
  obtain ⟨left,right,zero⟩:=root_coordinates
  constructor
  · intro sum
    have drop : last *ᵥ x=0 := by
      funext i
      by_cases h:i.val=13 <;> simp [last,Matrix.mulVec,dotProduct,h,sum]
    refine ⟨partials *ᵥ x,?_,?_⟩
    · change roots *ᵥ (partials *ᵥ x)=x
      rw [Matrix.mulVec_mulVec,right,Matrix.sub_mulVec,Matrix.one_mulVec,drop,sub_zero]
    · rintro c rfl
      rw [Matrix.mulVec_mulVec,left,Matrix.one_mulVec]
  · rintro ⟨c,rfl,_⟩
    have h:=congrArg (fun f : Fin 1→ℤ=>f 0) (Matrix.mulVec_mulVec c total roots)
    rw [zero,Matrix.zero_mulVec] at h
    simpa [total,Matrix.mulVec,dotProduct] using h

theorem orientations :
    Ladder.Axial.Indexed.lambda (true::(List.replicate 10 true++[true]))=14 := by
  rw [Ladder.Axial.Indexed.ladder_count,Ladder.all_top]

end MuThree.Application.SpeyerExample
