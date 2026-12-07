import Applications.PolygonCells
import Mathlib.Data.Fintype.CardEmbedding

/-! Label the actual polygon vertices and edges as cells are attached.
On an incoming side of a new cell, its two corners coincide in reverse
order with the endpoints of the chosen old side. All other corners are
new. Adjacent gluing sides and vertices of arbitrary degree are allowed. -/
noncomputable section
namespace MuThree.Application.Polygon
open scoped BigOperators

def rimStart {n} (T : Dissection n) (j : Fin n) : Side T.excess :=
  ⟨child j,⟨1,by unfold size; omega⟩⟩

def previous {n} (c : Fin (n+1)) (nz : c.val≠0) : Fin n := ⟨c.val-1,by have := c.isLt; omega⟩

theorem child_previous {n} (c : Fin (n+1)) (h : c.val≠0) : child (previous c h)=c := by
  apply Fin.ext; dsimp [child,previous]; omega

@[simp] theorem previous_child {n} (j : Fin n) (h) : previous (child j) h=j := by
  apply Fin.ext; simp [previous,child]

def Seed {n} (T : Dissection n) := {s : Side T.excess // s.1.val=0 ∨ 2≤s.2.val}

def origin {n} (T : Dissection n) (s : Side T.excess) : Seed T :=
  if h : s.1.val=0 ∨ 2≤s.2.val then ⟨s,h⟩ else
    let j := previous s.1 (by tauto)
    if s.2.val=0 then origin T (step (T.parent j)) else origin T (T.parent j)
termination_by s.1.val
decreasing_by all_goals have := T.earlier (previous s.1 (by tauto)); dsimp [step,previous] at *; omega

theorem seed_origin {n} {T : Dissection n} (u : Seed T) : origin T u.val=u := by
  rw [origin, dif_pos u.property]
  exact Subtype.ext rfl

theorem shared_start {n} (T : Dissection n) (j : Fin n) :
    origin T (childSide j)=origin T (step (T.parent j)) := by
  rw [origin]
  simp [childSide,child,previous]

theorem shared_end {n} (T : Dissection n) (j : Fin n) :
    origin T (rimStart T j)=origin T (T.parent j) := by
  rw [origin]
  simp [rimStart,child,previous]

theorem next_shared {n} (T : Dissection n) (j : Fin n) : step (childSide j)=rimStart T j := by
  apply congrArg (Sigma.mk (child j)); apply Fin.ext
  simp [step,childSide,rimStart,size] <;> omega

def baseColor {n} (T : Dissection n) (c : Fin (n+1)) : Bool :=
  if h : c.val=0 then false else
    let j := previous c h
    !(xor (baseColor T (T.parent j).1) (decide ((T.parent j).2.val%2=1)))
termination_by c.val
decreasing_by have := T.earlier (previous c h); dsimp [previous] at *; omega

def value {n} (T : Dissection n) (s : Side T.excess) :=
  xor (baseColor T s.1) (decide (s.2.val%2=1))

theorem next_value {n} (T : Dissection n) (s : Side T.excess) : value T (step s)= !value T s := by
  change xor (baseColor T s.1) (decide ((step s).2.val%2=1)) = _
  have q : decide ((step s).2.val%2=1)= !decide (s.2.val%2=1) := by
    have := s.2.isLt
    dsimp [step,size] at *
    split <;> by_cases p : s.2.val%2=1 <;> simp_all <;> omega
  rw [q]
  unfold value
  cases baseColor T s.1 <;> cases decide (s.2.val%2=1) <;> rfl

private theorem child_color {n} (T : Dissection n) (j : Fin n) :
    baseColor T (child j)= !value T (T.parent j) := by
  rw [baseColor]
  simp [child,previous,value]

theorem color_origin {n} (T : Dissection n) (s : Side T.excess) :
    value T (origin T s).val=value T s := by
  induction s using origin.induct T with
  | case1 s hs => rw [origin,dif_pos hs]
  | case2 s hs j hj rec =>
    rw [origin,dif_neg hs,if_pos hj]
    have hit := child_previous s.1 (show s.1.val≠0 by tauto)
    change child j=s.1 at hit
    rw [rec,next_value]
    change _ = xor (baseColor T s.1) (decide (s.2.val%2=1))
    rw [hj,←hit,child_color]
    simp
  | case3 s hs j hj rec =>
    rw [origin,dif_neg hs,if_neg hj,rec]
    have hit := child_previous s.1 (show s.1.val≠0 by tauto)
    change child j=s.1 at hit
    have one : s.2.val=1 := by omega
    change _ = xor (baseColor T s.1) (decide (s.2.val%2=1))
    rw [one,←hit,child_color]
    simp

def ActualEdge {n} (T : Dissection n) := {s : Side T.excess // ∀j : Fin n,s≠childSide j}
def Exposed {n} (T : Dissection n) := {s : Side T.excess // (∀j : Fin n,s≠childSide j) ∧
    (∀j : Fin n,s≠T.parent j)}

def endpoints {n} (T : Dissection n) (e : ActualEdge T) : Seed T × Seed T :=
  (origin T e.val,origin T (step e.val))

theorem opposite_colors {n} (T : Dissection n) (e : ActualEdge T) :
    value T (endpoints T e).1.val ≠ value T (endpoints T e).2.val := by
  simp only [endpoints,color_origin,next_value]
  cases value T e.val <;> decide

end MuThree.Application.Polygon
