import Applications.FlagDiskDrawing
import Applications.FlagMatchingTable
import MuThree.FlagLabelsExamples

/-! Shortest-distance certificates for actual disk regions, including
the unaligned Braden cut. A potential on darts descends to the quotient
of the physical face walks. A decreasing neighbor certifies every upper
bound and the edge inequalities certify the matching lower bounds. -/
noncomputable section
namespace MuThree.Application.FlagRibbonDistances
open FlagDiskDrawing
variable {D : Type} (B : Ribbon D)

def next (d : D) := if B.leaf (B.edge d) then d else B.turn (B.edge d)

theorem same_next (d : D) : face B d=face B (next B d) := by
  unfold next
  cases h:B.leaf (B.edge d) <;> simp [h,turn_face B d]

theorem same_iter (d : D) (k : ℕ) : face B d=face B ((next B)^[k] d) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih.trans (by rw [Function.iterate_succ_apply']; exact same_next B _)

structure Certificate (start : D) (level : D→ℕ) (key : D→D) (bound : ℕ) : Prop where
  reaches (d) : ∃k : Fin bound,(next B)^[k.val] d=key d
  constant (d) : level d=level (next B d)
  steps (d) : level (B.edge d)≤level d+1 ∧ level d≤level (B.edge d)+1
  zero : level start=0
  root (d) : level d=0 → key d=key start
  descend (d) : 0<level d → ∃z,key z=key d ∧ level (B.edge z)+1=level d

variable {B} {s : D} {level : D→ℕ} {key : D→D} {b : ℕ} (C : Certificate B s level key b)

def height : Region B→ℕ :=
  Quot.lift level (by intro x y h; obtain ⟨a,rfl⟩:=h; simpa [next,a] using C.constant x)

theorem within {x y} (h : (dual B).Adj x y) : height C y≤height C x+1 := by
  obtain ⟨_,d,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩:=h
  · exact (C.steps d).1
  · exact (C.steps d).2

theorem lower {x y} (w : (dual B).Walk x y) : height C y≤height C x+w.length := by
  induction w with
  | nil => simp
  | cons e rem ih => have h:=within C e; simp only [SimpleGraph.Walk.length_cons];omega

include C

theorem same_key (d : D) : face B d=face B (key d) := by
  obtain ⟨k,h⟩:=C.reaches d
  exact (same_iter B d k).trans (congrArg (face B) h)

theorem path (d : D) : ∃w : (dual B).Walk (face B s) (face B d),w.length=level d := by
  generalize h:level d=k
  induction k using Nat.strong_induction_on generalizing d with
  | h k ih =>
    by_cases z:k=0
    · have zero : level d=0 := h.trans z
      have eqn : face B s=face B d := (same_key C s).trans ((congrArg (face B) (C.root d zero).symm).trans (same_key C d).symm)
      exact ⟨(SimpleGraph.Walk.nil : (dual B).Walk (face B s) (face B s)).copy rfl eqn,by simp [z]⟩
    obtain ⟨q,hq,dist⟩:=C.descend d (by omega)
    obtain ⟨w,hw⟩:=ih (level (B.edge q)) (by omega) (B.edge q) rfl
    have eqn : face B q=face B d := (same_key C q).trans ((congrArg (face B) hq).trans (same_key C d).symm)
    have ne : face B (B.edge q)≠face B d:=by
      intro same
      have different:=congrArg (height C) same
      change level (B.edge q)=level d at different
      omega
    have edge : (dual B).Adj (face B (B.edge q)) (face B d):=⟨ne,q,Or.inr ⟨eqn,rfl⟩⟩
    exact ⟨w.concat edge,by rw [SimpleGraph.Walk.length_concat,hw,dist,h]⟩

theorem distance (d : D) : (dual B).dist (face B s) (face B d)=level d := by
  obtain ⟨w,hw⟩:=path C d
  have up:=SimpleGraph.dist_le w
  have reach : (dual B).Reachable (face B s) (face B d):=⟨w⟩
  obtain ⟨v,hv⟩:=reach.exists_walk_length_eq_dist
  have down:=lower C v
  change level d≤level s+v.length at down
  rw [C.zero,hv,zero_add] at down
  omega

end MuThree.Application.FlagRibbonDistances
