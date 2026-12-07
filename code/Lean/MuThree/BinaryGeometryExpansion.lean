import MuThree.BinaryGeometryCells

/-! ## Subdivision of marked exterior links

On the side of the selected corner, subdivision replaces an edge by a
path of length three. On the other side the exterior walk follows that
path backwards and traces both pendant legs, each out and back. This
file gives the local arcs, pairs every arc with its reverse, and proves
the exact effect of replacing steps on a face's first return.
-/

namespace MuThree.BinaryGeometry.Expansion
open MuThree.BinaryGeometry.Web

inductive Point where
  | a | b | x | y | legX | legY
  deriving DecidableEq

open Point

def insideRoute : List (Point × Point) := [(a,x),(x,y),(y,b)]
def outsideRoute : List (Point × Point) :=
  [(b,y),(y,legY),(legY,y),(y,x),(x,legX),(legX,x),(x,a)]

theorem rim_surgery :
    let darts := insideRoute ++ outsideRoute
    darts.Nodup ∧ (∀ d ∈ darts, (d.2,d.1) ∈ darts) ∧
    (darts.countP (fun d => decide (d.1=x)))=3 ∧
    (darts.countP (fun d => decide (d.1=y)))=3 ∧
    (darts.countP (fun d => decide (d.1=legX)))=1 ∧
    (darts.countP (fun d => decide (d.1=legY)))=1 := by
  simp [insideRoute,outsideRoute]

theorem iter_add (f : H → H) (s t : Nat) (h : H) :
    iter f (s+t) h = iter f t (iter f s h) := by
  induction t with
  | zero => rfl
  | succ n ih => exact congrArg f ih

/-- A half-edge lies in a replacement path, with 'index' measured in the
direction of the face walk. Positive weights give at least one segment. -/
structure Slot (weight : H → Nat) where
  old : H
  index : Nat
  valid : index < weight old

def first (weight : H → Nat) (positive : ∀ e, 0<weight e) (e : H) : Slot weight :=
  ⟨e,0,positive e⟩

def step (f : H → H) (weight : H → Nat) (positive : ∀ e, 0<weight e)
    (s : Slot weight) : Slot weight :=
  if h : s.index+1 < weight s.old then ⟨s.old,s.index+1,h⟩
  else first weight positive (f s.old)

def cost (f : H → H) (weight : H → Nat) (e : H) : Nat → Nat
  | 0 => 0
  | n+1 => cost f weight e n + weight (iter f n e)

theorem partial_run (f : H → H) (w : H → Nat) (hw : ∀ e, 0<w e)
    (e : H) (k : Nat) (hk : k<w e) :
    iter (step f w hw) k (first w hw e) = ⟨e,k,hk⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iter,ih (by omega)]
    simp [step,hk]

theorem local_run (f : H → H) (w : H → Nat) (hw : ∀ e, 0<w e) (e : H) :
    iter (step f w hw) (w e) (first w hw e) = first w hw (f e) := by
  have pos := hw e
  have eq : w e = (w e-1)+1 := by omega
  have time := congrArg (fun k => iter (step f w hw) k (first w hw e)) eq
  dsimp only at time
  rw [time]
  rw [iter,partial_run f w hw e (w e-1) (by omega)]
  simp [step,show ¬(w e - 1 + 1 < w e) by omega]

theorem whole_runs (f : H → H) (w : H → Nat) (hw : ∀ e, 0<w e) (e : H) (n : Nat) :
    iter (step f w hw) (cost f w e n) (first w hw e) =
      first w hw (iter f n e) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cost,iter_add,ih,local_run]; rfl

private theorem locate_time (f : H → H) (w : H → Nat) (e : H) (n k : Nat)
    (hk : k < cost f w e n) :
    ∃ j<n, ∃ i<w (iter f j e), k=cost f w e j+i := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases lt : k < cost f w e n
    · obtain ⟨j,hj,rest⟩ := ih lt
      exact ⟨j,by omega,rest⟩
    · refine ⟨n,by omega,k-cost f w e n,?_,by omega⟩
      rw [cost] at hk
      omega

theorem expanded_period (f : H → H) (w : H → Nat) (hw : ∀ e,0<w e) (e : H) (n : Nat)
    (orig : Period f e n) :
    Period (step f w hw) (first w hw e) (cost f w e n) := by
  obtain ⟨hn,returns,minimal⟩ := orig
  refine ⟨?_,?_,?_⟩
  · cases n with
    | zero => contradiction
    | succ n => simp only [cost]; have := hw (iter f n e); omega
  · simp [whole_runs,returns]
  · intro k hk hkbound same
    obtain ⟨j,hj,i,hi,rfl⟩ := locate_time f w e n k hkbound
    rw [iter_add,whole_runs,partial_run _ _ _ _ _ hi] at same
    obtain ⟨sameEdge,stage⟩ := Slot.mk.inj same
    have zero : j=0 := by
      apply Classical.byContradiction
      intro nonzero
      exact minimal j (by omega) hj sameEdge
    subst j
    change i=0 at stage
    simp [cost,stage] at hk

end MuThree.BinaryGeometry.Expansion
