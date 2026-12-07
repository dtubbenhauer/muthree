import MuThree.AffineWindows

namespace MuThree.Affine.Mean

/-! Equation of §7E for the quadratic Casimir of λ=ρ−θ, in the
normalization (e_i−e_j,e_i−e_j)=2. The calculation uses the actual
coordinates and elementary finite sums. -/

def isumTo : Nat → (Nat→Int) → Int
  | 0,_ => 0
  | n+1,f => isumTo n f + f n

private theorem isum_congr {n : Nat} {f g : Nat→Int} (same : ∀ i<n, f i=g i) :
    isumTo n f = isumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [isumTo,isumTo,ih (fun i h => same i (by omega)),same n (by omega)]

private theorem isum_add (n : Nat) (f g : Nat→Int) :
    isumTo n (fun i=>f i+g i)=isumTo n f+isumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp [isumTo,ih]; omega

private theorem isum_single (n t : Nat) (v : Int) :
    isumTo n (fun i => if i=t then v else 0) = if t<n then v else 0 := by
  induction n with
  | zero => simp [isumTo]
  | succ n ih => simp only [isumTo,ih]; repeat' split <;> omega

private theorem squares (m n : Nat) :
    6 * isumTo n (fun i => 3*((m:Int)-i)*((m:Int)-i)) =
      18*(n:Int)*m*m - 18*(m:Int)*n*((n:Int)-1) + 3*(n:Int)*((n:Int)-1)*(2*(n:Int)-1) := by
  induction n with
  | zero => simp [isumTo]
  | succ n ih => simp only [isumTo,Int.natCast_succ]; grind

def lambdaCoord (m i : Nat) : Int :=
  (m:Int)-i - (if i=0 then 1 else 0) + (if i=2*m then 1 else 0)

theorem lambdaCoord_eq (m : Nat) (i : Fin (2*m+1)) : lambdaCoord m i.val=Windows.lambda m i := rfl

def casimir (m : Nat) : Int := isumTo (2*m+1) (fun i =>
  lambdaCoord m i * (lambdaCoord m i + 2*((m:Int)-i)))

theorem casimir_value (m : Nat) (hm : 2≤m) :
    casimir m = (m:Int)*(m+1)*(2*m+1)-8*m+2 := by
  have point (i : Nat) : lambdaCoord m i*(lambdaCoord m i+2*((m:Int)-i)) =
      (3*((m:Int)-i)*((m:Int)-i) + (if i=0 then 1-4*(m:Int) else 0)) +
        (if i=2*m then 1-4*(m:Int) else 0) := by
    by_cases z : i=0
    · subst i; simp [lambdaCoord,show 0≠2*m by omega]; grind
    · by_cases top : i=2*m
      · subst i; simp [lambdaCoord,z]; grind
      · simp [lambdaCoord,z,top];grind
  unfold casimir
  rw [isum_congr (fun i _ => point i),isum_add,isum_add,isum_single,isum_single]
  have h := squares m (2*m+1)
  simp at h ⊢
  grind

theorem casimir_bound (m : Nat) (hm : 2≤m) :
    2*casimir m ≤ (m*(2*m+1):Nat)*(2*(m:Int)+2) := by
  rw [casimir_value m hm]
  simp
  grind

/-- Integer floor of the square root. The two inequalities allow a cutoff
with no rounding error in the stated degree bound. -/
def rootFloor : Nat → Nat
  | 0 => 0
  | n+1 =>
    let old := rootFloor n
    if (old+1)*(old+1)≤n+1 then old+1 else old

theorem rootFloor_bounds (n : Nat) :
    rootFloor n*rootFloor n ≤ n ∧ n < (rootFloor n+1)*(rootFloor n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [rootFloor]
    split
    · rename_i hit
      have gt := Nat.mul_self_lt_mul_self (show rootFloor n+1<rootFloor n+1+1 by omega)
      omega
    · omega

def sumNat (xs : List Nat) (f : Nat→Nat) := Parabolic.sumBy xs f

private theorem pair_square (x y : Nat) : 2*x*y ≤ x*x+y*y := by
  rcases Nat.le_total x y with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    apply Nat.le_trans (Nat.le_add_right _ (d*d))
    exact Nat.le_of_eq (by grind)
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    apply Nat.le_trans (Nat.le_add_right _ (d*d))
    exact Nat.le_of_eq (by grind)

private theorem cross_square (x : Nat) (xs : List Nat) :
    2*x*sumNat xs id ≤ xs.length*(x*x)+sumNat xs (fun k=>k*k) := by
  induction xs with
  | nil => simp [sumNat,Parabolic.sumBy]
  | cons y ys ih =>
    have b := pair_square x y
    change _ ≤ (ys.length+1)*(x*x) + (y*y+sumNat ys (fun k=>k*k))
    change 2*x*(y+sumNat ys id)≤_
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul]
    omega

theorem cauchy (xs : List Nat) :
    sumNat xs id * sumNat xs id ≤ xs.length*sumNat xs (fun k=>k*(k+1)) := by
  have square (l : List Nat) : sumNat l id*sumNat l id ≤ l.length*sumNat l (fun k=>k*k) := by
    induction l with
    | nil => simp [sumNat,Parabolic.sumBy]
    | cons x xs ih =>
      have b := cross_square x xs
      change (x+sumNat xs id)*(x+sumNat xs id)≤(xs.length+1)*(x*x+sumNat xs (fun k=>k*k))
      have expand : (x+sumNat xs id)*(x+sumNat xs id)=x*x+2*x*sumNat xs id+sumNat xs id*sumNat xs id := by grind
      rw [expand]
      simp only [Nat.add_mul,Nat.one_mul,Nat.mul_add]
      omega
  have bigger (l : List Nat) : sumNat l (fun k=>k*k)≤sumNat l (fun k=>k*(k+1)) := by
    induction l with
    | nil => decide
    | cons x xs ih => exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) ih
  exact Nat.le_trans (square xs) (Nat.mul_le_mul_left _ (bigger xs))

private theorem tail_mass (xs : List Nat) (B : Nat) :
    (B+1)*(xs.length - xs.countP (fun k => k≤B)) ≤ sumNat xs id := by
  induction xs with
  | nil => simp [sumNat,Parabolic.sumBy]
  | cons x xs ih =>
    have cnt := List.countP_le_length (l:=xs) (p:=fun k => decide (k≤B))
    change (B+1)*((xs.length+1)-(x::xs).countP _)≤x+sumNat xs id
    simp only [List.countP_cons,decide_eq_true_eq]
    by_cases small : x≤B
    · simp [small];omega
    · simp [small]
      rw [show xs.length+1-xs.countP (fun k=>decide (k≤B)) =
        (xs.length-xs.countP (fun k=>decide (k≤B)))+1 by omega,Nat.mul_add,Nat.mul_one]
      omega

theorem half_charge_of_square (charges : List Nat) (A : Nat)
    (square : (2*sumNat charges id)*(2*sumNat charges id) ≤ A*(charges.length*charges.length)) :
    charges.length≤2*charges.countP (fun j => j≤rootFloor A) := by
  let L := charges.length
  let B := rootFloor A
  let good := charges.countP (fun j => j≤B)
  have firstSq : (2*sumNat charges id)*(2*sumNat charges id)≤A*(L*L) := square
  change L≤2*good
  by_cases h : L≤2*good
  · exact h
  · have bad : L<2*(L-good) := by omega
    have mass := tail_mass charges B
    change (B+1)*(L-good)≤sumNat charges id at mass
    have prod := Nat.mul_lt_mul_of_pos_left bad (show 0<B+1 by omega)
    have expand : (B+1)*(2*(L-good)) = 2*((B+1)*(L-good)) := by grind
    have low : (B+1)*L < 2*sumNat charges id := by omega
    have lower := Nat.mul_self_lt_mul_self low
    have root := (rootFloor_bounds (A)).2
    have upper := Nat.mul_le_mul_right (L*L) (Nat.le_of_lt root)
    have norm : ((B+1)*L)*((B+1)*L)=(B+1)*(B+1)*(L*L) := by grind
    change A*(L*L) ≤ (B+1)*(B+1)*(L*L) at upper
    omega

/-- The half-mass estimate used in §7E, stated as an integer count of
charge values ≤ floor(a√(N+1)). The lists record one item per tableau or
per root string, with all multiplicities retained. -/
theorem half_charge (charges strings : List Nat) (a N : Nat) (same : charges.length=strings.length)
    (first : sumNat charges id = a*sumNat strings id)
    (moment : 4*sumNat strings (fun k=>k*(k+1)) ≤ (N+1)*strings.length) :
    charges.length ≤ 2*charges.countP (fun j => j≤rootFloor (a*a*(N+1))) := by
  let L := charges.length
  let S := sumNat strings id
  let Z := sumNat strings (fun k=>k*(k+1))
  have sq : S*S≤L*Z := by simpa [S,L,Z,same] using cauchy strings
  have mom : 4*Z≤(N+1)*L := by simpa [Z,L,same] using moment
  have firstSq : (2*sumNat charges id)*(2*sumNat charges id) ≤ a*a*(N+1)*(L*L) := by
    have u := Nat.mul_le_mul_left (4*(a*a)) sq
    have v := Nat.mul_le_mul_left ((a*a)*L) mom
    have one : 4*(a*a)*(L*Z)=((a*a)*L)*(4*Z) := by grind
    have two : (2*sumNat charges id)*(2*sumNat charges id) = 4*(a*a)*(S*S) := by rw [first]; unfold S;grind
    have three : a*a*(N+1)*(L*L)=(a*a*L)*((N+1)*L) := by grind
    omega
  exact half_charge_of_square charges _ firstSq

end MuThree.Affine.Mean
