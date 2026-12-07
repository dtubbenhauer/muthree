import MuThree.AffineWalkBlocks

namespace MuThree.Affine.Walks

def bitLength (n : Nat) := n.log2+1

theorem value_le_bits (n : Nat) : n≤2^bitLength n := by
  by_cases z : n=0
  · simp [z]
  · exact Nat.le_of_lt ((Nat.log2_lt z).mp (by unfold bitLength; omega))

theorem remove_bits {E L q : Nat} (h : 2^E ≤ 2^L*q) :
    2^(E-L) ≤ q := by
  by_cases tiny : E≤L
  · rw [Nat.sub_eq_zero_of_le tiny,Nat.pow_zero]
    by_cases z : q=0
    · simp [z] at h
    · omega
  · have split : 2^E=2^L*2^(E-L) := by
      calc 2^E = 2^(L+(E-L)) := congrArg (2^·) (by omega)
           _ = _ := Nat.pow_add _ _ _
    rw [split] at h
    exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos (by decide))

def blockBits (h : Nat) := 2*(h-bitLength (h+1))

theorem block_bits (h : Nat) : 2^blockBits h ≤ pathPower h 0 0 (2*h) := by
  have small := value_le_bits (h+1)
  have err := Nat.pow_le_pow_left small 2
  have cost := Nat.mul_le_mul_right (pathPower h 0 0 (2*h)) err
  have combined := Nat.le_trans (block_mass h) cost
  rw [←Nat.pow_mul,←Nat.pow_mul] at combined
  have e : h*2-bitLength (h+1)*2=blockBits h := by unfold blockBits; omega
  simpa [e] using remove_bits combined

private theorem power_blocks (h n : Nat) :
    (pathPower h 0 0 (2*h))^n ≤ pathPower h 0 0 (n*(2*h)) := by
  induction n with
  | zero => simp [pathPower]
  | succ n ih =>
    rw [Nat.pow_succ,Nat.add_mul,Nat.one_mul]
    exact Nat.le_trans (Nat.mul_le_mul_right _ ih) (join_power h _ _ 0 0 0)

def rowBits (h k : Nat) := blockBits h * (k/h)

theorem row_bits (h k : Nat) (hh : 1≤h) : 2^rowBits h k ≤ pathPower h 0 0 (2*k) := by
  have block := Nat.pow_le_pow_left (block_bits h) (k/h)
  rw [←Nat.pow_mul] at block
  have used := Nat.le_trans block (power_blocks h (k/h))
  have remainder := positive_even h (k%h) hh
  have append := join_power h ((k/h)*(2*h)) (2*(k%h)) 0 0 0
  have total : k/h*(2*h)+2*(k%h)=2*k := by
    have euclid := Nat.mod_add_div k h
    calc k/h*(2*h)+2*(k%h) = 2*(k%h+h*(k/h)) := by grind
         _ = 2*k := by rw [euclid]
  rw [total] at append
  exact Nat.le_trans used (Nat.le_trans (Nat.le_mul_of_pos_right _ remainder) append)

def familyBits (h : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => rowBits h k + familyBits h k

theorem family_bits (h n : Nat) (hh : 1≤h) : 2^familyBits h n ≤ familySize h n := by
  induction n with
  | zero => simp [familyBits,familySize]
  | succ n ih =>
    rw [familyBits,familySize,Nat.pow_add]
    exact Nat.mul_le_mul (row_bits h n hh) ih

def loss (m h : Nat) : Nat :=
  bitLength (h*(m*(2*m+1))+1)+(2*m+1)*bitLength (2*m+1)

theorem bounded_walk_exponent (m h : Nat) (hm : 2≤m) (hh : 1≤h) (D : Windows.KLWindows m)
    (kostka : Nat→Nat) (nr : NR_charge_formula m kostka) (spherical : Windows.NR_spherical D kostka)
    (c : Windows.Window (2*m+1)) (hc : Windows.inCoset m c)
    (rightMax : ∀ g, Windows.Bruhat (Windows.right c g) c) :
    ∃ d : Int, 1≤d ∧ d≤((2*h+1)*(m*(2*m+1)):Nat) ∧ 2^(familyBits h (m-1)-loss m h) ≤
        Windows.normalizeCoeff (D.polynomial D.longest c) ((D.coxLength c:Int)-D.coxLength D.longest) d := by
  obtain ⟨d,lo,hi,lower⟩ := bounded_walk_coefficient m h hm hh D kostka nr spherical c hc rightMax
  refine ⟨d,lo,hi,remove_bits ?_⟩
  have overhead := Nat.mul_le_mul (value_le_bits (h*(m*(2*m+1))+1)) (Windows.factorial_bit_cost (2*m+1))
  have result := Nat.le_trans (Nat.le_trans (family_bits h (m-1) hh) lower) (Nat.mul_le_mul_right _ overhead)
  simpa [loss,bitLength,Nat.pow_add] using result

end MuThree.Affine.Walks
