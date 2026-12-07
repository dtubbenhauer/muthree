import MuThree.Flags

namespace MuThree.Flags.Abacus

/-- Unconjugated partition (p−1)ρ + t w₀ρ. The inverse permutation is
listed by its residues, with indices starting at zero. -/
def shiftedRows (p : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => ((p-1)*xs.length+x) :: shiftedRows p xs

def betaNumbers (p : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => (p*xs.length+x) :: betaNumbers p xs

def stair : Nat → Nat
  | 0 => 0
  | n+1 => n + stair n

theorem stair_eq_triangle (n : Nat) : stair n = triangle n := by
  have h : ∀ a, 2 * stair a = a*(a-1) := by
    intro a
    induction a with
    | zero => decide
    | succ a ih =>
      simp only [stair,Nat.add_sub_cancel,Nat.mul_add,Nat.add_mul,Nat.one_mul]
      cases a with
      | zero => decide
      | succ b =>
        simp only [Nat.add_sub_cancel,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at *
        omega
  unfold triangle
  have := h n
  omega

private theorem sum_append (xs ys : List Nat) : (xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

private theorem perm_sum {xs ys : List Nat} (h : xs.Perm ys) : xs.sum=ys.sum := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [ih]
  | swap a b xs => simp [Nat.add_left_comm]
  | trans h k ih ik => exact ih.trans ik

private theorem range_sum (n : Nat) : (List.range n).sum = stair n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ,sum_append,stair,ih,Nat.add_comm]

theorem row_sum (p : Nat) (xs : List Nat) :
    (shiftedRows p xs).sum = (p-1)*stair xs.length + xs.sum := by
  induction xs with
  | nil => simp [stair,shiftedRows]
  | cons x xs ih =>
    simp [shiftedRows,stair,Nat.mul_add,ih]
    omega

theorem slide_abacus (p : Nat) (hp : 0<p) (xs : List Nat) (small : ∀ x∈xs, x<p) :
    (betaNumbers p xs).map (·%p) = xs ∧
    ((betaNumbers p xs).map (·/p)).sum = stair xs.length := by
  induction xs with
  | nil => simp [betaNumbers,stair]
  | cons x xs ih =>
    obtain ⟨rem,steps⟩ := ih (fun a ha => small a (by simp [ha]))
    have hx := small x (by simp)
    simp [betaNumbers,rem,steps,Nat.mod_eq_of_lt hx,Nat.mul_add_div hp,Nat.div_eq_of_lt hx,stair]

private theorem weakly_descending (p : Nat) (xs : List Nat) (small : ∀ x∈xs, x<p) :
    (shiftedRows p xs).Pairwise (· ≥ ·) := by
  induction xs with
  | nil => simp [shiftedRows]
  | cons a as ih =>
    rw [shiftedRows,List.pairwise_cons]
    refine ⟨?_,ih (fun x hx => small x (by simp [hx]))⟩
    intro z hz
    have entry_bound (ys : List Nat) (hy : ∀ y∈ys, y<p) :
        ∀ t ∈ shiftedRows p ys, t ≤ (p-1)*ys.length := by
      induction ys with
      | nil => simp [shiftedRows]
      | cons y ys ry =>
        intro t ht
        obtain h|h := List.mem_cons.mp ht
        · subst t
          have := hy y (by simp)
          simp [Nat.mul_add]; omega
        · have h' := ry (fun b hb => hy b (by simp [hb])) t h
          simp [Nat.mul_add]; omega
    have h := entry_bound as (fun x hx => small x (by simp [hx])) z hz
    omega

/-- For every permutation, the rows are a partition of p·binom(D,2).
Sliding the beads puts one on each runner 0,...,D−1, with precisely
binom(D,2) elementary slides. This is the empty-core abacus display. -/
theorem empty_core_and_weight (p d : Nat) (hp : 0<p) (bound : d≤p)
    (xs : List Nat) (perm : xs.Perm (List.range d)) :
    (shiftedRows p xs).Pairwise (· ≥ ·) ∧
    (shiftedRows p xs).sum = p*triangle d ∧
    ((betaNumbers p xs).map (·%p)).Perm (List.range d) ∧
    ((betaNumbers p xs).map (·/p)).sum = triangle d := by
  have sm (x : Nat) (hx : x∈xs) := Nat.lt_of_lt_of_le (List.mem_range.mp (perm.mem_iff.mp hx)) bound
  have len : xs.length = d := by simpa using perm.length_eq
  have sum : xs.sum = stair d := (perm_sum perm).trans (range_sum d)
  obtain ⟨rem,steps⟩ := slide_abacus p hp xs sm
  refine ⟨weakly_descending p xs sm,?_,by rw [rem]; exact perm,?_⟩
  · rw [row_sum,len,sum,←stair_eq_triangle]
    rw [show p*stair d = ((p-1)+1)*stair d by congr 1; omega,Nat.add_mul,Nat.one_mul]
  · simpa [len,stair_eq_triangle] using steps

end MuThree.Flags.Abacus
