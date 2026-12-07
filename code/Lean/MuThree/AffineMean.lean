import MuThree.AffineWeights
import MuThree.AffineRates

namespace MuThree.Affine.Mean

def rootWeight (N : Nat) (p : Nat × Nat) (j : Nat) : List Int :=
  (List.finRange N).map fun i => (if i.val=p.1 then (j:Int) else 0) - (if i.val=p.2 then (j:Int) else 0)

/-- The root-space trace of the Casimir and the usual finite sl₂-string
decomposition. The two summands refer to EF and FE separately. The
Cartan contribution on weight zero vanishes, and the Casimir acts there
by (λ,λ+2ρ). The subsequent normalized moment is derived from these laws. -/
structure RootStrings (m : Nat) (W : CharacterData m) where
  halfLengths : Nat × Nat → List Nat
  zeroMultiplicity : ∀ p∈pairs (2*m+1), (halfLengths p).length=zeroDim W
  multiplicity : ∀ p∈pairs (2*m+1), ∀ j,
    W.mult (rootWeight (2*m+1) p j) = (halfLengths p).countP (fun k => j≤k)
  traceEF : Nat × Nat → Nat
  traceFE : Nat × Nat → Nat
  midpointEF : ∀ p ∈ pairs (2*m+1), traceEF p = sumNat (halfLengths p) (fun k => k*(k+1))
  midpointFE : ∀ p ∈ pairs (2*m+1), traceFE p = sumNat (halfLengths p) (fun k => k*(k+1))
  casimir_trace : (Parabolic.sumBy (pairs (2*m+1)) (fun p => traceEF p+traceFE p) : Int) =
    casimir m * (zeroDim W : Int)

def allStrings (S : RootStrings m W) := (pairs (2*m+1)).flatMap S.halfLengths

theorem pairs_number (m : Nat) : (pairs (2*m+1)).length=m*(2*m+1) := by
  have step (n : Nat) : (pairs (n+1)).length = (pairs n).length+n := by
    unfold pairs
    rw [List.range_succ,List.flatMap_append,List.length_append];simp
  induction m with
  | zero => simp [pairs,List.range_succ]
  | succ m ih =>
    rw [show 2*(m+1)+1=(2*m+1)+1+1 by omega,step,step,ih]
    grind

private theorem append_sum {α : Type} (xs ys : List α) (f : α→Nat) :
    Parabolic.sumBy (xs++ys) f=Parabolic.sumBy xs f+Parabolic.sumBy ys f := by
  induction xs with
  | nil => simp [Parabolic.sumBy]
  | cons x xs ih => simp [Parabolic.sumBy,ih];omega

theorem flat_sum {α β : Type} (xs : List α) (b : α→List β) (f : β→Nat) :
    Parabolic.sumBy (xs.flatMap b) f=Parabolic.sumBy xs (fun u=>Parabolic.sumBy (b u) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [append_sum,Parabolic.sumBy,ih]

theorem count_strings (m : Nat) (W : CharacterData m) (S : RootStrings m W) :
    (allStrings S).length=m*(2*m+1)*zeroDim W := by
  have aux (l : List (Nat × Nat)) (inside : ∀ p∈l, p∈pairs (2*m+1)) :
      (l.flatMap S.halfLengths).length=l.length*zeroDim W := by
    induction l with
    | nil => simp
    | cons p ps ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul,
        S.zeroMultiplicity p (inside _ (by simp)),ih (fun q h => inside q (List.mem_cons_of_mem _ h))]
      omega
  simpa [allStrings,pairs_number] using aux (pairs (2*m+1)) (fun _ h => h)

theorem casimir_moment (m : Nat) (hm : 2≤m) (W : CharacterData m) (S : RootStrings m W) :
    4*sumNat (allStrings S) (fun k => k*(k+1)) ≤ (m*(2*m+1))*(2*m+2)*zeroDim W := by
  let square := fun k : Nat => k*(k+1)
  have identity (l : List (Nat × Nat)) (inside : ∀ p∈l, p∈pairs (2*m+1)) :
      Parabolic.sumBy l (fun p => S.traceEF p+S.traceFE p) = 2*Parabolic.sumBy (l.flatMap S.halfLengths) square := by
    induction l with
    | nil => simp [Parabolic.sumBy]
    | cons p ps ih =>
      have a := S.midpointEF p (inside _ (by simp))
      have b := S.midpointFE p (inside _ (by simp))
      have t := ih (fun z hz => inside z (List.mem_cons_of_mem _ hz))
      simp only [Parabolic.sumBy,List.flatMap_cons,append_sum,t]
      unfold sumNat at a b; dsimp [square]
      omega
  have eq := S.casimir_trace
  rw [identity _ (fun _ h => h)] at eq
  have cb := Int.mul_le_mul_of_nonneg_right (casimir_bound m hm) (Int.natCast_nonneg (zeroDim W))
  change 4*Parabolic.sumBy ((pairs (2*m+1)).flatMap S.halfLengths) square ≤ _
  simp only [Int.natCast_mul] at eq
  have target : (4:Int)*(Parabolic.sumBy ((pairs (2*m+1)).flatMap S.halfLengths) square) ≤
      (↑((m*(2*m+1))*(2*m+2)*zeroDim W):Int) := by
    simp
    grind
  omega

def degreeCut (m : Nat) :=
  let a := m*(2*m+1)
  rootFloor (a*a*(2*m+2))

/-- Moment calculation pooling all positive roots, so that no independence
between the strings at different roots is required. -/
theorem small_charge_mass (m : Nat) (hm : 2≤m) (W : CharacterData m) (S : RootStrings m W)
    (charges : List Nat) (size : charges.length=zeroDim W) (first : sumNat charges id≤sumNat (allStrings S) id) :
    charges.length≤2*charges.countP (fun j => j≤degreeCut m) := by
  let a := m*(2*m+1)
  let D := zeroDim W
  let strings := allStrings S
  let J := sumNat charges id
  let K := sumNat strings id
  let Z := sumNat strings (fun k=>k*(k+1))
  have CS := cauchy strings
  have len := count_strings m W S
  change strings.length=a*D at len
  change K*K≤strings.length*Z at CS
  rw [len] at CS
  have moment := casimir_moment m hm W S
  change 4*Z≤a*(2*m+2)*D at moment
  have i := Nat.mul_le_mul first first
  change J*J≤K*K at i
  have b := Nat.mul_le_mul_left 4 (Nat.le_trans i CS)
  have c := Nat.mul_le_mul_left (a*D) moment
  have g : 4*(a*D*Z)=a*D*(4*Z) := by grind
  have t : (a*D)*(a*(2*m+2)*D)=a*a*(2*m+2)*(D*D) := by grind
  have sq : (2*sumNat charges id)*(2*sumNat charges id) ≤ (a*a*(2*m+2))*(charges.length*charges.length) := by
    rw [size]
    change 2*J*(2*J) ≤ a*a*(2*m+2)*(D*D)
    have e : 2*J*(2*J)=4*(J*J) := by grind
    omega
  exact half_charge_of_square charges (a*a*(2*m+2)) sq

private theorem sum_count_small (l : List Nat) (B : Nat) :
    Parabolic.sumBy (List.range (B+1)) (fun k => l.count k)=l.countP (fun k => k≤B) := by
  have add (xs : List Nat) (f g : Nat→Nat) :
      Parabolic.sumBy xs (fun i => f i+g i)=Parabolic.sumBy xs f+Parabolic.sumBy xs g := by
    induction xs with
    | nil => simp [Parabolic.sumBy]
    | cons x xs ih => simp [Parabolic.sumBy,ih];omega
  have indicator (x n : Nat) : Parabolic.sumBy (List.range n) (fun i => if x=i then 1 else 0) = if x<n then 1 else 0 := by
    induction n with
    | zero => simp [Parabolic.sumBy]
    | succ n ih =>
      rw [List.range_succ,append_sum,ih]
      simp only [Parabolic.sumBy,Nat.add_zero]
      by_cases a : x<n <;> by_cases b : x=n <;> by_cases c : x<n+1 <;> simp [a,b,c] <;> omega
  induction l with
  | nil =>
    simp only [List.countP_nil,List.count_nil]
    generalize List.range (B+1)=xs
    induction xs with
    | nil => rfl
    | cons _ _ ih => simp [Parabolic.sumBy,ih]
  | cons x xs ih =>
    simp only [List.count_cons,List.countP_cons,beq_iff_eq,decide_eq_true_eq]
    rw [add,ih,indicator]
    by_cases h : x≤B <;> simp [h,show (x<B+1) ↔ x≤B by omega]

/-- The finite quantitative third coefficient estimate once the first
charge moment has been obtained by differentiating the Weyl--Kostant
formula. That derivative is a separate input to this lemma. -/
theorem third_from_first_moment (m : Nat) (hm : 2≤m) (D : Windows.KLWindows m)
    (kostka : Nat→Nat) (spherical : Windows.NR_spherical D kostka) (W : CharacterData m)
    (S : RootStrings m W) (charges : List Nat) (histogram : ∀ j, charges.count j=kostka j)
    (size : charges.length=zeroDim W) (first : sumNat charges id≤sumNat (allStrings S) id)
    (c : Windows.Window (2*m+1)) (hc : Windows.inCoset m c) (max : ∀ g, Windows.Bruhat (Windows.right c g) c) :
    ∃ d : Int, 1≤d ∧ d≤2*(degreeCut m:Int)+(m*(2*m+1):Nat) ∧
      2^((m-1)*(2*m-1)) ≤ (2*m-1)^(2*m+1)*(2*(degreeCut m+1))*Windows.factorial (2*m+1)*
        Windows.normalizeCoeff (D.polynomial D.longest c) ((D.coxLength c:Int)-D.coxLength D.longest) d := by
  let B := degreeCut m
  obtain ⟨j,hj,top⟩ := Walks.maximum_to kostka B
  have upper (xs : List Nat) (inside : ∀ k∈xs, k≤B) :
      Parabolic.sumBy xs (fun k=>charges.count k)≤xs.length*kostka j := by
    induction xs with
    | nil => simp [Parabolic.sumBy]
    | cons k ks ih =>
      have v := top k (inside k (by simp))
      have t := ih (fun v hv => inside _ (List.mem_cons_of_mem _ hv))
      simp [Parabolic.sumBy,histogram,Nat.add_mul] at *;omega
  have sum := upper (List.range (B+1)) (fun k hk => by have := List.mem_range.mp hk;omega)
  rw [sum_count_small,List.length_range] at sum
  have low := small_charge_mass m hm W S charges size first
  have dimension := zero_bound m hm W
  rw [←size] at dimension
  change charges.length≤2*charges.countP (fun k => k≤B) at low
  have amt : charges.length≤2*((B+1)*kostka j) := by omega
  have freq := Nat.le_trans dimension (Nat.mul_le_mul_left _ amt)
  have pos : 0<kostka j := by
    by_cases z : kostka j=0
    · simp [z] at freq
    · omega
  obtain ⟨d,lo,hi,kl⟩ := Windows.spherical_to_ordinary m hm D kostka spherical c hc max j pos
  have mul := Nat.mul_le_mul_left ((2*m-1)^(2*m+1)*(2*(B+1))) kl
  refine ⟨d,lo,by dsimp [B] at hj;omega,?_⟩
  dsimp [B] at *
  simp only [Nat.mul_assoc] at mul freq ⊢
  exact Nat.le_trans freq mul

end MuThree.Affine.Mean
