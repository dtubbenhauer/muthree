import MuThree.HoneycombDisk
import MuThree.HoneycombRetracts

/-! The numerical last step in §5. The constant C controls the number
of shifted representatives per unsigned label. The estimate is uniform
and allows the larger, all-positive boundary 9(L+1). -/
namespace MuThree.Honeycomb

def squarePacking (L : Nat) := ((L-2)/8+1)^2

private theorem self_le_two_pow (a : Nat) : a+1≤2^a := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [Nat.pow_succ]
    have := Nat.two_pow_pos a
    omega

theorem shifted_label_count (L C : Nat) :
    C*(L+1)^2*3^(9*(L+1)) ≤ 2^(C+20*(L+1)) := by
  have a : C≤2^C := Nat.le_trans (by omega : C≤C+1) (self_le_two_pow C)
  have b : (L+1)^2≤2^(2*(L+1)) := by
    calc
      _ ≤ (2^(L+1))^2 := Nat.pow_le_pow_left (Nat.le_trans (by omega : L+1≤L+1+1) (self_le_two_pow (L+1))) 2
      _ = _ := by rw [←Nat.pow_mul,Nat.mul_comm]
  have c : 3^(9*(L+1)) ≤ 2^(18*(L+1)) := by
    calc
      _ ≤ (2^2)^(9*(L+1)) := Nat.pow_le_pow_left (by decide) _
      _ = _ := by rw [←Nat.pow_mul]; congr 1; omega
  have total := Nat.mul_le_mul (Nat.mul_le_mul a b) c
  simpa only [←Nat.pow_add,show C+2*(L+1)+18*(L+1)=C+20*(L+1) by omega] using total

theorem packing_margin (L C : Nat) (large : 8192*(C+1)≤L) :
    C + 20*(L+1) + L^2/512 ≤ squarePacking L := by
  let s := (L-2)/8+1
  have hs : 8*s≥L-1 := by dsimp [s]; omega
  have pos : 1≤L := by omega
  have a : L ≤ 9*s := by omega
  have big : 2048≤L := by omega
  have h1 : 2048*L ≤ L*L := Nat.mul_le_mul_right _ big
  have h2 : L*L≤81*(s*s) := by
    have := Nat.mul_le_mul a a
    have eq : 9*s*(9*s)=81*(s*s) := by grind
    omega
  have h3 : C≤L/8192 := by omega
  change _ ≤ s^2
  simp only [Nat.pow_two]
  omega

theorem quadratic_multiplicity (L C : Nat) (large : 8192*(C+1)≤L)
    (multiplicities : List Nat) (many : 2^squarePacking L ≤ multiplicities.sum)
    (shifts : multiplicities.length ≤ C*(L+1)^2*3^(9*(L+1))) :
    ∃ a ∈ multiplicities, 2^(L^2/512) ≤ a := by
  let loss := C+20*(L+1)
  have h := packing_margin L C large
  have le : loss≤squarePacking L := by dsimp [loss]; omega
  obtain ⟨a,mem,bound⟩ := large_coordinate multiplicities (squarePacking L) loss le many
    (Nat.le_trans shifts (shifted_label_count L C))
  exact ⟨a,mem,Nat.le_trans (Nat.pow_le_pow_right (by decide) (by dsimp [loss]; omega)) bound⟩

end MuThree.Honeycomb
