import MuThree.AffineFirstCharges
import MuThree.AffinePairProduct
import MuThree.AffineMeanOrder
import MuThree.AffineQuadratic

namespace MuThree.Affine.Mean

private theorem cutoff_size (m : Nat) (hm : 2≤m) :
    degreeCut m+1≤(2*m+1)^4 := by
  let N := 2*m+1
  let a := m*N
  have Npos : 2≤N := by dsimp [N];omega
  have grow : N+1≤N*N := by
    have g := Nat.mul_le_mul_right N Npos
    omega
  have bound := (rootFloor_bounds (a*a*(N+1))).1
  have step := Nat.mul_le_mul_left (a*a) grow
  have norm : (a*a)*(N*N)=(a*N)*(a*N) := by grind
  have root : rootFloor (a*a*(N+1))≤a*N := by
    by_cases h : rootFloor (a*a*(N+1))≤a*N
    · exact h
    · have lt := Nat.mul_self_lt_mul_self (show a*N<rootFloor (a*a*(N+1)) by omega)
      omega
  have rank : m≤N := by dsimp [N];omega
  have pr := Nat.mul_le_mul_right N (Nat.mul_le_mul_right N rank)
  have v : a*N≤N^3 := by simpa [a,Nat.pow_succ,Nat.mul_assoc] using pr
  have plus : N^3+1≤N^3*N := by
    have g := Nat.mul_le_mul_left (N^3) Npos
    have n := Nat.pow_pos (n:=3) (by omega : 0<N)
    omega
  change rootFloor (a*a*(N+1))+1≤N^4
  rw [Nat.pow_succ]
  omega

/-- The full third branch of Theorem 1E.3 on the actual two affine
windows. Its degree cutoff is integral and its exponent has explicit
O(N log N) loss. The hypotheses are the ordinary and graded Weyl--Kostant
formulas, ordinary weight-space and root-string theory, the Casimir trace,
and the generic KL-basis and spherical identities. -/
theorem third_exponential_bound (m : Nat) (hm : 2≤m) (D : Windows.KLWindows m)
    (K : Nat→Nat) (spherical : Windows.NR_spherical D K) (W : CharacterData m)
    (S : RootStrings m W) (F : Kostant.Formulas m W K)
    (c : Windows.Window (2*m+1)) (hc : Windows.inCoset m c) (max : ∀g, Windows.Bruhat (Windows.right c g) c) :
    ∃ d : Int, 1≤d ∧ d≤2*(degreeCut m:Int)+(m*(2*m+1):Nat) ∧
      2^(m*(2*m+1)-((2*(2*m+1)+5)*Walks.bitLength (2*m+1)+2*(2*m+1))) ≤
        Windows.normalizeCoeff (D.polynomial D.longest c) ((D.coxLength c:Int)-D.coxLength D.longest) d := by
  obtain ⟨charges,hist,size,first⟩ := Kostant.charge_profile m W K F S
  obtain ⟨d,lo,hi,lower⟩ := third_from_first_moment m hm D K spherical W S charges hist size (Nat.le_of_eq first) c hc max
  let N := 2*m+1
  let b := Walks.bitLength N
  let B := degreeCut m
  let T := (2*m-1)^N*(2*(B+1))*Windows.factorial N
  let q := Windows.normalizeCoeff (D.polynomial D.longest c) ((D.coxLength c:Int)-D.coxLength D.longest) d
  have top : 2^((m-1)*(2*m-1))≤T*q := lower
  have Npos : 2≤N := by dsimp [N];omega
  have bits : N≤2^b := Walks.value_le_bits N
  have base : 2*m-1≤2^b := Nat.le_trans (by dsimp [N];omega) bits
  have bpos : 1≤b := by dsimp [b,Walks.bitLength];omega
  have power : (2*m-1)^N ≤ 2^(b*N) := by rw [Nat.pow_mul];exact Nat.pow_le_pow_left base _
  have cut : B+1≤2^(b*4) := by
    rw [Nat.pow_mul]
    exact Nat.le_trans (cutoff_size m hm) (Nat.pow_le_pow_left bits _)
  have fac : Windows.factorial N≤2^(N*b) := Windows.factorial_bit_cost N
  have prod := Nat.mul_le_mul (Nat.mul_le_mul power (Nat.mul_le_mul_left 2 cut)) fac
  have exp : T≤2^(b*N+1+b*4+N*b) := by simpa [T,Nat.pow_add,Nat.mul_assoc] using prod
  have result := Walks.remove_bits (Nat.le_trans top (Nat.mul_le_mul_right q exp))
  have rank : m*(2*m+1)≤(m-1)*(2*m-1)+2*N := by
    have restore : m-1+1=m := by omega
    have restore2 : 2*m-1+1=2*m := by omega
    calc m*(2*m+1) = (m-1+1)*(2*m-1+1+1) := by rw [restore,restore2]
         _ ≤ _ := by dsimp [N];simp [Nat.add_mul,Nat.mul_add];omega
  have cost : b*N+1+b*4+N*b≤(2*N+5)*b := by
    have e : (2*N+5)*b=b*N+N*b+b*4+b := by grind
    omega
  have exponent : m*N-((2*N+5)*b+2*N)≤(m-1)*(2*m-1)-(b*N+1+b*4+N*b) := by
    change m*N≤_ at rank
    omega
  exact ⟨d,lo,hi,Nat.le_trans (Nat.pow_le_pow_right (by decide) exponent) result⟩

end MuThree.Affine.Mean
