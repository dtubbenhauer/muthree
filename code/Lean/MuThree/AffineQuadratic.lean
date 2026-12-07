import MuThree.AffineRates

namespace MuThree.Affine.Walks

/-! Integer estimates removing the block, charge-bin and finite-Weyl losses.
Reciprocal integers parameterize all positive exponent tolerances. -/

private theorem square_le_power (n : Nat) : (n+4)*(n+4)≤2^(n+4) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have a : (n+1+4)*(n+1+4) ≤ 2*((n+4)*(n+4)) := by
      simp [Nat.mul_add,Nat.add_mul]
      omega
    have b := Nat.mul_le_mul_left 2 ih
    calc (n+1+4)*(n+1+4) ≤ 2*2^(n+4) := Nat.le_trans a b
         _ = _ := by rw [Nat.mul_comm,←Nat.pow_succ]

def bitsThreshold (r : Nat) := (2*r+4)*(2*r+4)

private theorem small_bits {r n : Nat} (large : bitsThreshold r≤n) : r*bitLength n ≤ n := by
  let k := n.log2
  change r*(k+1)≤n
  by_cases low : k<2*r+4
  · have a := Nat.mul_le_mul (show r≤2*r+4 by omega) (show k+1≤2*r+4 by omega)
    exact Nat.le_trans a large
  · have hk : 4≤k := by omega
    have sq := square_le_power (k-4)
    rw [Nat.sub_add_cancel hk] at sq
    have nz : n≠0 := by intro z; subst n; simp [k] at low
    have powle := Nat.log2_self_le nz
    have h : r*(k+1)≤k*k := by
      have rlt : r+1≤k := by omega
      have mul := Nat.mul_le_mul_right k rlt
      have rk : r≤k := by omega
      simp [Nat.add_mul,Nat.mul_add] at mul ⊢
      omega
    exact Nat.le_trans h (Nat.le_trans sq powle)

private theorem row_loss {Q h : Nat} (hq : 1≤Q) (hh : 1≤h)
    (width : Q*bitLength (h+1) ≤ h) (k : Nat) :
    Q*(2*k) ≤ Q*rowBits h k + 2*Q*h + 2*k := by
  let b := bitLength (h+1)
  let d := k/h
  let s := k%h
  have bsmall : b≤h := Nat.le_trans (Nat.le_mul_of_pos_left _ hq) width
  have restore : h-b+b=h := Nat.sub_add_cancel bsmall
  have euclid : s+h*d=k := Nat.mod_add_div _ _
  have rem : s≤h := Nat.le_of_lt (Nat.mod_lt _ hh)
  have br : Q*b*d≤h*d := Nat.mul_le_mul_right _ width
  have sr : Q*s ≤ Q*h := Nat.mul_le_mul_left _ rem
  have eq : Q*(2*k) = Q*(2*(h-b)*d) + 2*(Q*b*d)+2*(Q*s) := by
    calc Q*(2*k) = Q*(2*(s+(h-b+b)*d)) := by rw [restore,euclid]
         _ = _ := by grind
  change Q*(2*k) ≤ Q*(2*(h-b)*d)+2*Q*h+2*k
  have ns : 2*Q*h=2*(Q*h) := by grind
  omega

private def ideal : Nat → Nat
  | 0 => 0
  | n+1 => 2*n+ideal n

private theorem ideal_succ (n : Nat) : ideal (n+1)=n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ideal,ih]; grind

private theorem family_loss {Q h : Nat} (hq : 1≤Q) (hh : 1≤h) (width : Q*bitLength (h+1)≤h) (n : Nat) :
    Q*ideal n ≤ Q*familyBits h n + (2*Q*h)*n + ideal n := by
  induction n with
  | zero => simp [ideal,familyBits]
  | succ n ih =>
    have step := row_loss hq hh width n
    simp only [ideal,familyBits,Nat.mul_add,Nat.mul_one]
    omega

private theorem overhead_bound (m h : Nat) (hm : 2≤m) (_hh : 1≤h) (small : h≤m) :
    loss m h ≤ (2*m+1+3)*bitLength (2*m+1) := by
  let N := 2*m+1
  have npos : 1≤N := by dsimp [N]; omega
  have mn : m≤N := by dsimp [N]; omega
  have hn : h+1≤N := by omega
  have power : h*(m*N)+1 ≤ N^3 := by
    have pos : 1≤m*N := Nat.mul_pos (by omega) npos
    have a := Nat.mul_le_mul hn (Nat.mul_le_mul_right N mn)
    have e : (h+1)*(m*N)=h*(m*N)+m*N := by grind
    have f : N*(N*N)=N^3 := by grind
    omega
  have strict : N<2^bitLength N := (Nat.log2_lt (by omega : N≠0)).mp (by unfold bitLength; omega)
  have cmp := Nat.pow_lt_pow_left (n:=3) strict (by decide)
  rw [←Nat.pow_mul] at cmp
  have log := (Nat.log2_lt (n:=h*(m*N)+1) (k:=bitLength N*3) (by omega)).mpr (Nat.lt_of_le_of_lt power cmp)
  change bitLength (h*(m*N)+1)+N*bitLength N≤(N+3)*bitLength N
  have lbound : bitLength (h*(m*N)+1) ≤ 3*bitLength N := by unfold bitLength at log ⊢; omega
  have id : (N+3)*bitLength N=N*bitLength N+3*bitLength N := Nat.add_mul _ _ _
  omega

/-- One explicit asymptotic threshold. A large h removes the fixed loss
per block, then m absorbs endpoint, finite-Weyl, and pigeonhole losses. -/
def chosenHeight (r : Nat) := bitsThreshold (16*r)+1

def chosenRank (r : Nat) := 16*r*chosenHeight r + bitsThreshold (24*r) + 24*r + 4

theorem eventual_exponent (r m : Nat) (hr : 1≤r) (big : chosenRank r≤m) :
    m*m - m*m/r ≤ familyBits (chosenHeight r) (m-1)-loss m (chosenHeight r) := by
  let h := chosenHeight r
  let N := 2*m+1
  let B := familyBits h (m-1)
  let F := loss m h
  let E := B-F
  have hpos : 1≤h := by unfold h chosenHeight; omega
  have hbits := small_bits (r:=16*r) (n:=h+1) (by unfold h chosenHeight; omega)
  have hwide : 8*r*bitLength (h+1) ≤ h := by
    have e : 16*r*bitLength (h+1)=2*(8*r*bitLength (h+1)) := by grind
    omega
  have crude := family_loss (Q:=8*r) (by omega) hpos hwide (m-1)
  have hm : 4≤m := by unfold chosenRank at big; omega
  have limit : 16*r*h≤m := by unfold chosenRank at big; dsimp [h]; omega
  have rsmall : 24*r≤m := by unfold chosenRank at big; omega
  have hsmall : h≤m := Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega : 0<16*r)) limit
  have Nbound : N≤3*m := by dsimp [N]; omega
  have bound := overhead_bound m h (by omega) hpos hsmall
  have mlarge := small_bits (r:=24*r) (n:=N) (by unfold chosenRank at big; dsimp [N]; omega)
  have logsmall : 8*r*bitLength N≤m := by
    have e : 24*r*bitLength N=3*(8*r*bitLength N) := by grind
    omega
  have derr : (8*r)*F ≤ 4*(m*m) := by
    have nw : N+3≤4*m := by dsimp [N]; omega
    have a := Nat.mul_le_mul_left (8*r) bound
    have b := Nat.mul_le_mul nw logsmall
    change (8*r)*F ≤ (8*r)*((N+3)*bitLength N) at a
    have e : (8*r)*((N+3)*bitLength N)=(N+3)*(8*r*bitLength N) := by grind
    have q : (4*m)*m=4*(m*m) := by grind
    omega
  have widthErr : (2*(8*r)*h)*(m-1) ≤ m*m := by
    apply Nat.mul_le_mul _ (by omega)
    have eq : 2*(8*r)*h=16*r*h := by grind
    omega
  have linear := Nat.mul_le_mul_right m rsmall
  have old : ideal (m-1) = (m-2)*(m-1) := by
    have hh := ideal_succ (m-2)
    rwa [show m-2+1=m-1 by omega] at hh
  have almost : m*m ≤ ideal (m-1)+3*m := by
    let z := m-2
    have mdef : m=z+2 := by dsimp [z];omega
    rw [old,mdef]
    simp [Nat.mul_add,Nat.add_mul]
    omega
  have below : ideal (m-1) ≤ m*m := by rw [old]; exact Nat.mul_le_mul (by omega) (by omega)
  have orig := Nat.mul_le_mul_left (8*r) almost
  have delta : B ≤ E+F := by dsimp [E]; omega
  have consume := Nat.mul_le_mul_left (8*r) delta
  change 8*r*ideal (m-1) ≤ 8*r*B+(2*(8*r)*h)*(m-1)+ideal (m-1) at crude
  have linId : (8*r)*(3*m)=24*r*m := by grind
  simp only [Nat.mul_add] at orig consume
  have bulk : (8*r)*(m*m) ≤ (8*r)*E+8*(m*m) := by omega
  have lhs : (8*r)*(m*m)=8*(r*(m*m)) := by grind
  have rhs : (8*r)*E=8*(r*E) := by grind
  have scaled : r*(m*m) ≤ r*E+m*m := by omega
  have floor : m*m-E ≤ m*m/r := by
    apply (Nat.le_div_iff_mul_le hr).mpr
    by_cases low : m*m≤E
    · simp [Nat.sub_eq_zero_of_le low]
    · have recover : (m*m-E)+E=m*m := Nat.sub_add_cancel (by omega)
      have c := congrArg (r*·) recover
      change r*(m*m-E+E)=r*(m*m) at c
      rw [Nat.mul_add] at c
      rw [Nat.mul_comm]
      omega
  change m*m-m*m/r ≤ E
  omega

/-- Reciprocal-integer tolerance form of Lemma 7C.2. For each r choose h
and the rank threshold before m and before the ordinary coset representative.
The resulting exponent m²−floor(m²/r) is at least (1−1/r)m². -/
theorem second_exponential_bound (r : Nat) (hr : 1≤r) :
    ∃ K M : Nat, ∀ m ≥ M, ∀ (D : Windows.KLWindows m) (kostka : Nat→Nat),
      NR_charge_formula m kostka → Windows.NR_spherical D kostka →
      ∀ c : Windows.Window (2*m+1), Windows.inCoset m c → (∀ g, Windows.Bruhat (Windows.right c g) c) →
      ∃ d : Int, 1≤d ∧ d≤(K*(m*m):Nat) ∧ 2^(m*m-m*m/r) ≤
        Windows.normalizeCoeff (D.polynomial D.longest c) ((D.coxLength c:Int)-D.coxLength D.longest) d := by
  let h := chosenHeight r
  refine ⟨3*(2*h+1),chosenRank r,?_⟩
  intro m hm D k nr spherical c hc hmax
  have mpos : 2≤m := by unfold chosenRank at hm; omega
  have hpos : 1≤h := by unfold h chosenHeight;omega
  obtain ⟨d,lo,hi,coeff⟩ := bounded_walk_exponent m h mpos hpos D k nr spherical c hc hmax
  have a : m*(2*m+1)≤3*(m*m) := by
    have eq := Nat.mul_le_mul_left m (by omega : 2*m+1≤3*m)
    have norm : m*(3*m)=3*(m*m) := by grind
    omega
  have b := Nat.mul_le_mul_left (2*h+1) a
  have norm : (2*h+1)*(3*(m*m)) = (3*(2*h+1))*(m*m) := by grind
  have cut : (2*h+1)*(m*(2*m+1)) ≤ 3*(2*h+1)*(m*m) := by omega
  exact ⟨d,lo,Int.le_trans hi (by exact_mod_cast cut),Nat.le_trans
    (Nat.pow_le_pow_right (by decide) (eventual_exponent r m hr hm)) coeff⟩

end MuThree.Affine.Walks
