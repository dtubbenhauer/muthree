import MuThree.HoneycombGrowth

/-! Degree bookkeeping in the closed A₂ spider, pp. 28–29. Circle
removal contributes 0 or ±2, digon removal ±1, and a square smoothing
carries no degree. On deleting the internal vertices, a digon reconnects
one pair of loose ends and can close at most one additional circle. A
square reconnects two pairs and can close at most two additional circles.
A nonzero bracket coefficient has at least one term in its reduction. -/
namespace MuThree.SpiderDegrees

/-- A path to one Laurent monomial in a Kuperberg reduction tree.
v counts trivalent vertices and c counts crossingless vertex-free circles. -/
inductive Term : Nat → Nat → Int → Prop
  | empty : Term 0 0 0
  | circle {v c d} (h : Term v c d) (e : Int) (q : e= -2 ∨ e=0 ∨ e=2) :
      Term v (c+1) (d+e)
  | digon {v c d} (closed : Nat) (ports : closed≤1) (h : Term v (c+closed) d)
      (e : Int) (q : e= -1 ∨ e=1) : Term (v+2) c (d+e)
  | square {v c d} (closed : Nat) (ports : closed≤2) (h : Term v (c+closed) d) :
      Term (v+4) c d

theorem term_bound {v c d} (t : Term v c d) :
    -(2*(v:Int)+2*c)≤d ∧ d≤2*v+2*c := by
  induction t with
  | empty => decide
  | circle _ e q ih => rcases q with rfl|rfl|rfl <;> simp only [Int.natCast_add,Int.cast_ofNat_Int] at * <;> omega
  | digon k hk _ e q ih => rcases q with rfl|rfl <;> simp only [Int.natCast_add,Int.cast_ofNat_Int] at * <;> omega
  | square k hk _ ih => simp only [Int.natCast_add,Int.cast_ofNat_Int] at *;omega

/-- Matching shifts ±s in a self-dual decomposition yield a nonzero
endomorphism of degree 2|s|. The web-to-Hom bracket normalization may
translate degrees by b in either direction. -/
theorem shift_bound {v b : Nat} {s j : Int} (dim : Term v 0 j)
    (calibration : 2*(s.natAbs:Int) ≤ j+b) :
    2*s.natAbs ≤ 2*v+b := by
  have h := (term_bound dim).2
  omega

/-- Double the disk, retaining both copies of each of the two triangle
orientations in its coordinate box. Forking contributes one vertex per
negative leg on each sheet. -/
theorem disk_shift_bound (L : Nat) (v b : Nat) (s j : Int) (h : Term v 0 j)
    (verts : v≤4*(2*L+2)^2+6*(L+1)) (legs : b≤9*(L+1))
    (calibration : 2*(s.natAbs:Int) ≤ j+b) :
    s.natAbs ≤ 32*(L+1)^2 := by
  have bound := shift_bound h calibration
  have size : (2*L+2)^2=4*(L+1)^2 := by grind
  have linear : L+1≤(L+1)^2 := by
    have h := Nat.mul_le_mul_left (L+1) (by omega : 1≤L+1)
    simpa [Nat.pow_two] using h
  omega

end MuThree.SpiderDegrees
