import Applications.OrdinaryCutDepth
import Applications.FlagKwon
import MuThree.FlagLabelsAligned

/-! The dual regions of an aligned matching are the common central region
and one pocket per arc. The two sides of each arc connect its pocket
to the center. This computes every boundary depth and inputs precisely the
local signed-depth rule of Russell / MPT, with column one on the left. -/
noncomputable section
namespace MuThree.Application.FlagMatchingTable
open MuThree.FlagLabels OrdinaryCutDepth

def dual (r : ℕ) : SimpleGraph (Option (Fin r)) where
  Adj a b := (a=none ∧ b≠none) ∨ (b=none ∧ a≠none)
  symm _ _:=Or.symm
  loopless _ h:=by rcases h with h|h <;> exact h.2 h.1

theorem fromPocket {r} (i : Fin r) (v : Option (Fin r)) :
    (FlagMatchingTable.dual r).dist (some i) v=if v=some i then 0 else if v=none then 1 else 2 := by
  cases v with
  | none => simpa using ((SimpleGraph.dist_eq_one_iff_adj (G:=FlagMatchingTable.dual r)).mpr
      (show (FlagMatchingTable.dual r).Adj (some i) none from Or.inr ⟨rfl,Option.noConfusion⟩))
  | some j =>
    by_cases h:i=j
    · subst j;simp
    have a : (FlagMatchingTable.dual r).Adj (some i) none:=Or.inr ⟨rfl,Option.noConfusion⟩
    have b : (FlagMatchingTable.dual r).Adj none (some j):=Or.inl ⟨rfl,Option.noConfusion⟩
    let w:=SimpleGraph.Walk.cons a (SimpleGraph.Walk.cons b SimpleGraph.Walk.nil)
    have hi:=(SimpleGraph.dist_le w)
    have lo:=(show (FlagMatchingTable.dual r).Reachable (some i) (some j) from ⟨w⟩).one_lt_dist_of_ne_of_not_adj
      (by simpa) (by simp [FlagMatchingTable.dual])
    change (FlagMatchingTable.dual r).dist (some i) (some j)≤2 at hi
    simp [Ne.symm h]
    omega

def region (r j : ℕ) := if h:j%2=1 ∧ j/2<r then some (⟨j/2,h.2⟩ : Fin r) else none

def depth (r j : ℕ) := (dual r).dist none (region r j)

theorem read_depth {r j : ℕ} (h : j≤2*r) : depth r j=j%2 := by
  unfold depth region
  split_ifs with odd
  · rw [odd.1]
    exact SimpleGraph.dist_eq_one_iff_adj.mpr (Or.inl ⟨rfl,Option.noConfusion⟩)
  · have even:j%2=0:=by omega
    simp [even]

def negative (bs : List Bool) (j : ℕ) :=
  if j%2=0 then signAt bs (j/2) else !signAt bs (j/2)

def tableau (r : ℕ) (neg : ℕ→Bool) (d : ℕ→ℕ) :=
  (List.finRange 3).map (fun c=>(List.range' 1 (2*r)).filter (fun k=>
    decide (box (neg (k-1)) ((d k:ℤ)-d (k-1)) c=1)))

theorem one_leg (bs : List Bool) (j : ℕ) (inside : j<2*bs.length) (c : Fin 3) :
    decide (box (negative bs j) ((depth bs.length (j+1):ℤ)-depth bs.length j) (Fin.rev c)=1)=
      containsLetter (signAt bs) c j := by
  rw [read_depth (by omega),read_depth (by omega)]
  by_cases parity:j%2=0
  · have next:(j+1)%2=1:=by omega
    cases sign:signAt bs (j/2) <;> fin_cases c <;> simp [negative,parity,next,containsLetter,sign,width,box,Fin.rev]
  · have odd:j%2=1:=by omega
    have next:(j+1)%2=0:=by omega
    cases sign:signAt bs (j/2) <;> fin_cases c <;> simp [negative,parity,next,odd,containsLetter,sign,width,box,Fin.rev]

theorem signed (bs : List Bool) :
    tableau bs.length (negative bs) (depth bs.length)=signedColumns bs.length (signAt bs) := by
  let f:=fun c : Fin 3=>(List.range' 1 (2*bs.length)).filter (fun k=>
    decide (box (negative bs (k-1)) ((depth bs.length k:ℤ)-depth bs.length (k-1)) c=1))
  have col (c : Fin 3) : f (Fin.rev c)=signedColumn bs.length (signAt bs) c := by
    apply List.filter_congr
    intro k hk
    obtain ⟨j,hj,rfl⟩:=List.mem_range'.mp hk
    simp only [Nat.mul_one,Nat.one_mul,Nat.add_sub_cancel_left]
    simpa [Nat.add_comm] using one_leg bs j hj c
  change (List.finRange 3).map f=_
  have rows : List.finRange 3=[0,1,2] := rfl
  rw [signedColumns,rows]
  simpa [Fin.rev] using congrArg₂ List.cons (col 2) (congrArg₂ List.cons (col 1) (congrArg (fun a=>[a]) (col 0)))

end MuThree.Application.FlagMatchingTable
