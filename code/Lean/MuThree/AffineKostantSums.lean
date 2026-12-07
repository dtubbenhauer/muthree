import MuThree.AffineKostantPartition

namespace MuThree.Affine.Kostant

theorem total_append (xs ys : List α) (f : α→Int) :
    total (xs++ys) f=total xs f+total ys f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total,ih];omega

theorem total_flat (xs : List α) (b : α→List β) (f : β→Int) :
    total (xs.flatMap b) f=total xs (fun x=>total (b x) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total,ih,total_append]

theorem total_replicate (n : Nat) (a : α) (f : α→Int) :
    total (List.replicate n a) f=f a*n := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [List.replicate_succ,total,ih];grind

theorem total_one (xs : List α) : total xs (fun _=>1)=(xs.length:Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total,ih];omega

theorem total_mono (xs : List α) (f g : α→Int) (le : ∀x∈xs, f x≤g x) :
    total xs f≤total xs g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    have a := le x (by simp)
    have b := ih (fun x h=>le x (List.mem_cons_of_mem _ h))
    simp only [total];omega

theorem count_weighted (xs : List α) (pred : α→Bool) (c : Int) :
    c*(xs.countP pred:Int) = total xs (fun x=> if pred x then c else 0) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    cases h : pred x <;> simp [total,h,←ih] <;> grind

theorem range_select (n d : Nat) (f : Nat→Int) :
    total (List.range n) (fun i => if d=i then f i else 0)=if d<n then f d else 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [List.range_succ,total_append,ih]
    simp only [total,Int.add_zero]
    by_cases a : d<n <;> by_cases b : d=n <;> by_cases c : d<n+1 <;> simp [a,b,c] <;> omega

theorem hist_moment (xs : List α) (g : α→Nat) (H : Nat) (bounded : ∀x∈xs,g x≤H) (f : Nat→Int) :
    total (List.range (H+1)) (fun j=>f j*(xs.countP (fun x=>g x=j):Int))=total xs (fun x=>f (g x)) := by
  rw [total_congr _ (fun j _ => count_weighted _ _ (f j))]
  rw [total_swap]
  apply total_congr
  intro x hx
  simp only [decide_eq_true_eq,range_select]
  rw [if_pos (by have := bounded x hx;omega)]

theorem threshold_sum (n x : Nat) :
    total (List.range n) (fun r=>if r+1≤x then 1 else 0)=(min n x:Int) := by
  induction n with
  | zero => simp [total,Int.min_eq_left (Int.natCast_nonneg x)]
  | succ n ih =>
    rw [List.range_succ,total_append,ih]
    simp only [total,Int.add_zero]
    by_cases a : n+1≤x
    · simp [a,Int.min_eq_left (by omega : (n:Int)≤x),Int.min_eq_left (by omega : (n:Int)+1≤x)]
    · simp [a,Int.min_eq_right (by omega : (x:Int)≤n),Int.min_eq_right (by omega : (x:Int)≤n+1)]

theorem tail_moment (xs : List α) (g : α→Nat) (H : Nat) :
    total (List.range H) (fun r=>(xs.countP (fun x=>r+1≤g x):Int))=
      total xs (fun x=>(min H (g x):Int)) := by
  have expand (r : Nat) := count_weighted xs (fun x=>decide (r+1≤g x)) 1
  simp only [Int.one_mul,decide_eq_true_eq] at expand
  rw [total_congr _ (fun r _ => expand r)]
  rw [total_swap]
  exact total_congr _ (fun _ _ => threshold_sum _ _)

theorem max_exists (xs : List α) (f : α→Nat) : ∃ H,∀x∈xs,f x≤H := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨H,h⟩ := ih
    refine ⟨max (f x) H,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with e|inside
    · subst a;omega
    · have := h a inside;omega

theorem coordinate_le_degree (m : Nat) (x : counts m) (k : index m) : x k≤degree m x := by
  have aux (xs : List (index m)) (inside : k∈xs) : x k≤Parabolic.sumBy xs x := by
    induction xs with
    | nil => simp at inside
    | cons v vs ih =>
      rcases List.mem_cons.mp inside with e|h
      · subst v;simp [Parabolic.sumBy]
      · have := ih h;simp [Parabolic.sumBy];omega
  exact aux _ (List.mem_iff_getElem.mpr ⟨k.val, by simp,by simp⟩)

theorem fin_fetch (xs : List α) : (List.finRange xs.length).map (fun k=>xs[k.val])=xs := by
  apply List.ext_getElem <;> simp

end MuThree.Affine.Kostant
