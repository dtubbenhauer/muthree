import MuThree.StripMassNorm

namespace MuThree.StripMass.Norm
open MuThree.StripMass

/-- Sparse truncated polynomial matrix multiplication and cap evaluation are
linear over the integers. -/
private theorem sum_sub {a : Type} (xs : List a) (f g : a → Int) :
    (xs.map (fun i => f i-g i)).sum = (xs.map f).sum-(xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem sum_scale {a : Type} (xs : List a) (f : a → Int) (t : Int) :
    (xs.map (fun i => t*f i)).sum = t*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,ih,Int.mul_add]

theorem apply_sub (rows : Array (List (Fin 729 × Nat × Int))) (x y : Column) :
    applyRows rows (minus x y) = minus (applyRows rows x) (applyRows rows y) := by
  funext (i,d); simp only [applyRows,minus]
  rw [←sum_sub]; congr 1; apply List.map_congr_left; rintro ⟨j,e,a⟩ _
  by_cases h : e≤d.val <;> simp [h,Int.mul_sub]

theorem apply_scale (rows : Array (List (Fin 729 × Nat × Int))) (x : Column) (t : Int) :
    applyRows rows (times t x) = times t (applyRows rows x) := by
  funext (i,d); simp only [applyRows,times]
  rw [←sum_scale]; congr 1; apply List.map_congr_left; rintro ⟨j,e,a⟩ _
  by_cases h : e≤d.val <;> simp [h,Int.mul_left_comm]

theorem shut_sub (l : Hist) (d : Fin 3) (x y : Column) :
    closeWith l d (minus x y)=closeWith l d x-closeWith l d y := by
  unfold closeWith minus
  rw [←sum_sub]; congr 1; apply List.map_congr_left; rintro ⟨⟨_,i,e⟩,a⟩ _
  by_cases h : i<729 ∧ 0≤e ∧ e≤d.val <;> simp [h,Int.mul_sub]

theorem shut_scale (l : Hist) (d : Fin 3) (x : Column) (t : Int) :
    closeWith l d (times t x)=t*closeWith l d x := by
  unfold closeWith times
  rw [←sum_scale]; congr 1; apply List.map_congr_left; rintro ⟨⟨_,i,e⟩,a⟩ _
  by_cases h : i<729 ∧ 0≤e ∧ e≤d.val <;> simp [h,Int.mul_left_comm]

attribute [local irreducible] leftH matrixRows r

private theorem step_it (k : Nat) (x : Column) :
    minus (it (k+1) x) (it k x) = it k (minus (mul x) x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change minus (applyRows _ _) (applyRows _ _) = applyRows _ _
    rw [←apply_sub,ih]

private theorem it_h (k : Nat) : it k h=times (3^k) h := by
  induction k with
  | zero => funext z; simp [it,times]
  | succ k ih =>
    change applyRows _ (it k h) = _
    rw [ih,apply_scale]
    funext (i,d)
    change 3^k*mul h (i,d)=3^(k+1)*h (i,d)
    rw [identities.1,Int.pow_succ,Int.mul_assoc]

private theorem first_difference (k : Nat) (d : Fin 3) (x : Column) :
    shut d (it (k+1) x)-shut d (it k x)=shut d (it k (minus (mul x) x)) := by
  rw [←step_it]; exact (shut_sub _ _ _ _).symm

private theorem second_count (k : Nat) :
    shut 2 (it k g)=338*3^k+19 ∧ shut 0 (it k g)=0 := by
  induction k with
  | zero => exact ⟨identities.2.2.1,identities.2.2.2.2.2.1⟩
  | succ k ih =>
    have e := first_difference k 2 g
    have f := first_difference k 0 g
    change _=shut 2 (it k h) at e
    change _=shut 0 (it k h) at f
    rw [it_h] at e f
    unfold shut at e f
    rw [shut_scale] at e f
    change shut 2 (it (k+1) g)-shut 2 (it k g)=3^k*shut 2 h at e
    change shut 0 (it (k+1) g)-shut 0 (it k g)=3^k*shut 0 h at f
    rw [ih.1,identities.2.2.2.1] at e
    rw [ih.2,identities.2.2.2.2.2.2] at f
    rw [Int.pow_succ]; omega

/-- Degree zero and degree two of the actual squared signed-coordinate
contraction for n=k+2 before subtracting the matching and applying forks. -/
theorem all_top_norm (k : Nat) :
    shut 0 (it k r)=2 ∧ shut 2 (it k r)=169*3^k+19*((k:Int)+2)+2 := by
  induction k with
  | zero => exact ⟨identities.2.2.2.2.1,identities.2.1⟩
  | succ k ih =>
    have e := first_difference k 2 r
    have f := first_difference k 0 r
    change _=shut 2 (it k g) at e
    change _=shut 0 (it k g) at f
    rw [(second_count k).1,ih.2] at e
    rw [(second_count k).2,ih.1] at f
    rw [Int.pow_succ,Int.natCast_succ]; omega

end MuThree.StripMass.Norm
