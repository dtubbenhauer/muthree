import MuThree.StripMass

/-! Sum the all-top single-web coordinates in degrees zero and one for every
chain length. The base row, column and matrix in this module come from the
incidence lists and local spider weights in StripMass. -/
namespace MuThree.StripMass

attribute [local irreducible] left middle right
set_option maxRecDepth 6000

private theorem dot_sub (x y z : Vec) : dot x (sub y z) = dot x y - dot x z := by
  unfold dot sub
  generalize List.finRange 27 = is
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [Int.mul_sub]; omega

private theorem dot_scale (x y : Vec) (t : Int) : dot x (scale t y)=t*dot x y := by
  unfold dot scale
  generalize List.finRange 27 = is
  induction is with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons,ih,Int.mul_add]
    rw [Int.mul_left_comm]

private theorem act_sub (c : Matrix) (x y : Vec) : act c (sub x y) = sub (act c x) (act c y) :=
  funext (fun i => dot_sub (c i) x y)

private theorem act_scale (c : Matrix) (x : Vec) (t : Int) : act c (scale t x) = scale t (act c x) :=
  funext (fun i => dot_scale (c i) x t)

/-- Truncation modulo v² of the suffix product Mʲr, using the absence of
negative degrees in the normalized pieces. -/
def suffix : Nat → Vec × Vec
  | 0 => (right 0,right 1)
  | k+1 =>
    let p := suffix k
    (act (middle 0) p.1,add (act (middle 0) p.2) (act (middle 1) p.1))

def firstMoment (k : Nat) := dot (left 1) (suffix k).1 + dot (left 0) (suffix k).2

private theorem zero_suffix (k : Nat) : (suffix k).1=right 0 := by
  induction k with
  | zero => rfl
  | succ k ih => change act _ (suffix k).1 = _; rw [ih]; exact funext local_identities.1

def iter : Nat → Vec → Vec
  | 0, x => x
  | k+1, x => act (middle 0) (iter k x)

private theorem diff_suffix (k : Nat) : sub (suffix (k+1)).2 (suffix k).2 = iter k g := by
  induction k with
  | zero =>
    funext i
    change act _ (right 1) i + act _ (right 0) i - right 1 i =
      (act _ (right 1) i - right 1 i) + act _ (right 0) i
    omega
  | succ k ih =>
    change sub (add (act _ (suffix (k+1)).2) (act _ (suffix (k+1)).1))
      (suffix (k+1)).2 = act _ (iter k g)
    rw [←ih,act_sub,zero_suffix]
    change sub (add (act _ (suffix (k+1)).2) (act _ (right 0)))
      (add (act _ (suffix k).2) (act _ (suffix k).1)) = _
    rw [zero_suffix]
    funext i; unfold sub add; omega

private theorem diff_moment (k : Nat) : firstMoment (k+1)-firstMoment k = dot (left 0) (iter k g) := by
  rw [←diff_suffix,dot_sub]
  simp only [firstMoment,zero_suffix]; omega

private theorem diff_iter (k : Nat) : sub (iter (k+1) g) (iter k g) = iter k h := by
  induction k with
  | zero => rfl
  | succ k ih => change sub (act _ _) (act _ _) = act _ _; rw [←act_sub,ih]

private theorem iter_h (k : Nat) : iter k h = scale (3^k) h := by
  induction k with
  | zero => funext i; simp [iter,scale]
  | succ k ih =>
    change act _ (iter k h) = _
    rw [ih,act_scale]
    funext i
    change 3^k * act (middle 0) h i = 3^(k+1)*h i
    rw [local_identities.2.2.2.1,Int.pow_succ,Int.mul_assoc]

private theorem iter_g_count (k : Nat) : dot (left 0) (iter k g) = 338*3^k+9 := by
  induction k with
  | zero => exact local_identities.2.2.2.2.1
  | succ k ih =>
    have e := congrArg (dot (left 0)) (diff_iter k)
    rw [dot_sub,iter_h,dot_scale,local_identities.2.2.2.2.2,ih] at e
    rw [Int.pow_succ]; omega

/-- k interior cells correspond to n=k+2 flowers. Both cap terms are included. -/
theorem all_top_first_moment (k : Nat) :
    dot (left 0) (suffix k).1=2 ∧ firstMoment k=169*3^k+9*((k:Int)+2)-2 := by
  constructor
  · rw [zero_suffix]; exact local_identities.2.1
  · induction k with
    | zero => exact local_identities.2.2.1
    | succ k ih =>
      have e := diff_moment k
      rw [iter_g_count,ih] at e
      rw [Int.pow_succ,Int.natCast_succ]; omega

/-- Equality of the two integer moments forces all entries to be zero or one.
This implication holds even without a separate nonnegativity assumption. -/
theorem zero_one_of_equal_moments (xs : List Int) (equal : (xs.map (fun z => z*z)).sum=xs.sum) :
    ∀ z ∈ xs, z=0 ∨ z=1 := by
  have pos (z : Int) : 0 ≤ z*z-z := by
    rw [show z*z-z=z*(z-1) by rw [Int.mul_sub,Int.mul_one]]
    by_cases h : 1≤z
    · exact Int.mul_nonneg (by omega) (by omega)
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have bound (ys : List Int) : ys.sum ≤ (ys.map (fun z => z*z)).sum := by
    induction ys with
    | nil => decide
    | cons z ys ih => have := pos z; simp; omega
  induction xs with
  | nil => simp
  | cons z xs ih =>
    have hz := pos z
    have hb := bound xs
    simp only [List.map_cons,List.sum_cons] at equal
    have he : z*z-z=0 := by omega
    rw [show z*z-z=z*(z-1) by rw [Int.mul_sub,Int.mul_one]] at he
    have h01 : z=0 ∨ z=1 := (Int.mul_eq_zero.mp he).imp id (fun _ => by omega)
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact h01
    · exact ih (by omega) u hu

end MuThree.StripMass
