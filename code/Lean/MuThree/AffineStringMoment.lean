import MuThree.AffineLogConcave

namespace MuThree.Affine.Mean

open Kostant

def tail (xs : List Nat) (j : Nat) := xs.countP (fun k=>j≤k)

theorem tails (xs : List Nat) (H : Nat) (cap : ∀k∈xs,k≤H) :
    total (List.range H) (fun r=>(tail xs (r+1):Int))=total xs (fun k=>(k:Int)) := by
  change total _ (fun r=>(xs.countP (fun k=>r+1≤id k):Int))=_
  rw [tail_moment xs id H]
  simp only [id_eq]
  exact total_congr _ (fun k hk=>Int.min_eq_right (by have := cap _ hk;omega))

private theorem triangle (H k : Nat) (h : k≤H) :
    2*total (List.range H) (fun s=>(↑(k-(s+1)):Int))=(k:Int)*((k:Int)-1) := by
  induction k with
  | zero => simp [total_zero]
  | succ k ih =>
    have prev := ih (by omega)
    have step (s : Nat) : (↑(k+1-(s+1)):Int)=(↑(k-(s+1)):Int)+(if s+1≤k then 1 else 0) := by
      split <;> omega
    rw [total_congr _ (fun s _=>step s),total_add,threshold_sum,Int.min_eq_right (by omega : (k:Int)≤H)]
    simp only [Int.natCast_succ]
    grind

private theorem double_single (H k : Nat) (cap : k≤H) :
    2*total (List.range H) (fun s=>total (List.range H) (fun r=>if s+r+2≤k then 1 else 0))=
      (k:Int)*((k:Int)-1) := by
  have inner (s : Nat) :
      total (List.range H) (fun r=>if s+r+2≤k then 1 else 0)=(↑(k-(s+1)):Int) := by
    have e (r : Nat) : (s+r+2≤k) ↔ r+1≤k-(s+1) := by omega
    have same (r : Nat) : (if s+r+2≤k then (1:Int) else 0)=(if r+1≤k-(s+1) then (1:Int) else 0) := by simp only [e r]
    rw [total_congr _ (fun r _=>same r),threshold_sum,Int.min_eq_right (by omega)]
  rw [total_congr _ (fun s _=>inner s),triangle _ _ cap]

private theorem double_tails (xs : List Nat) (H : Nat) (cap : ∀k∈xs,k≤H) :
    2*total (List.range H) (fun s=>total (List.range H) (fun r=>(tail xs (s+r+2):Int))) =
      total xs (fun k=>(k:Int)*((k:Int)-1)) := by
  have entry (s r : Nat) :
      (tail xs (s+r+2):Int)=total xs (fun k=>if s+r+2≤k then 1 else 0) := by
    simpa [tail] using count_weighted xs (fun k=>decide (s+r+2≤k)) 1
  have inner (s : Nat) :
      total (List.range H) (fun r=>(tail xs (s+r+2):Int)) =
        total xs (fun k=>total (List.range H) (fun r=>if s+r+2≤k then 1 else 0)) := by
    rw [total_congr _ (fun r _=>entry s r),total_swap]
  rw [total_congr _ (fun s _=>inner s),total_swap,←total_mul]
  exact total_congr _ (fun k hk=>double_single H k (cap k hk))

theorem tail_antitone (xs : List Nat) (j : Nat) : tail xs (j+1)≤tail xs j := by
  induction xs with
  | nil => simp [tail]
  | cons x xs ih =>
    change (_::xs).countP _≤(_::xs).countP _
    simp only [List.countP_cons,decide_eq_true_eq]
    change xs.countP _≤xs.countP _ at ih
    split <;> split <;> omega

/-- The HMMS log-concavity inequality applied to the multiplicities along
one positive root, before normalization or any summation. -/
def HuhMatherneMeszarosStDizier (m : Nat) (W : CharacterData m) : Prop :=
  ∀p∈pairs (2*m+1), ∀j, W.mult (rootWeight (2*m+1) p j)*W.mult (rootWeight (2*m+1) p (j+2))≤
    W.mult (rootWeight (2*m+1) p (j+1))*W.mult (rootWeight (2*m+1) p (j+1))

/-- The double tail sum bounds the second falling factorial moment through
the square of the first, including the zero-string case. -/
theorem second_tail_bound (xs : List Nat)
    (lc : ∀ j, tail xs j*tail xs (j+2)≤tail xs (j+1)*tail xs (j+1)) :
    (total xs (fun k=>(k:Int)*((k:Int)+1)))*(xs.length:Int) ≤
      2*(total xs (fun k=>(k:Int)))*(total xs (fun k=>(k:Int))) +
        2*(total xs (fun k=>(k:Int)))*(xs.length:Int) := by
  obtain ⟨H,bound⟩ := max_exists xs id
  let R := List.range H
  let D := xs.length
  let M := total xs (fun k=>(k:Int))
  have norm : tail xs 0=D := by simp [tail,D]
  have sub (s r : Nat) : (D:Int)*(tail xs (s+r+2):Int)≤(tail xs (s+1):Int)*(tail xs (r+1):Int) := by
    have a := tail_submultiplicative (tail xs) (tail_antitone xs) lc (s+1) (r+1)
    rw [show (s+1)+(r+1)=s+r+2 by omega,norm,Nat.mul_comm _ D] at a
    exact_mod_cast a
  have factor : total R (fun s=> total R (fun r=>(tail xs (s+1):Int)*(tail xs (r+1):Int)))=M*M := by
    have eq (s : Nat) : total R (fun r=>(tail xs (s+1):Int)*(tail xs (r+1):Int))=M*(tail xs (s+1):Int) := by
      rw [total_mul,tails xs H bound,Int.mul_comm]
    rw [total_congr _ (fun s _=>eq s),total_mul,tails xs H bound]
  have inner (s : Nat) : (D:Int)* total R (fun r=>(tail xs (s+r+2):Int)) ≤
      total R (fun r=>(tail xs (s+1):Int)*(tail xs (r+1):Int)) := by
    rw [←total_mul]
    exact total_mono _ _ _ (fun r _=>sub s r)
  have sum := total_mono R _ _ (fun s _=>inner s)
  rw [total_mul,factor] at sum
  have twice := double_tails xs H bound
  change 2*total R _=_ at twice
  have plus : total xs (fun k=>(k:Int)*((k:Int)+1))=total xs (fun k=>(k:Int)*((k:Int)-1))+2*M := by
    rw [←total_mul,←total_add]
    exact total_congr _ (fun _ _=>by grind)
  rw [plus,←twice]
  change _ ≤ 2*M*M+2*M*(D:Int)
  have t := Int.mul_le_mul_of_nonneg_left sum (by decide : (0:Int)≤2)
  grind

end MuThree.Affine.Mean
