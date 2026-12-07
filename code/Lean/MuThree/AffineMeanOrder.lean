import MuThree.AffineStringMoment

namespace MuThree.Affine.Mean

open Kostant

private theorem casimir_identity (W : CharacterData m) (S : RootStrings m W) :
    2*(sumNat (allStrings S) (fun k=>k*(k+1)):Int)=casimir m*(zeroDim W:Int) := by
  have a := S.casimir_trace
  rw [←total_nat] at a
  have rhs (p : Nat×Nat) (hp : p∈pairs (2*m+1)) :
      ((S.traceEF p+S.traceFE p:Nat):Int)=2*total (S.halfLengths p) (fun k=>(↑(k*(k+1)):Int)) := by
    rw [S.midpointEF p hp,S.midpointFE p hp,total_nat];simp [sumNat];omega
  rw [total_congr _ (fun p hp=>rhs p hp),total_mul,←total_flat,total_nat] at a
  exact a

private theorem root_first_eq (W : CharacterData m) (S : RootStrings m W) (p q : Nat×Nat)
    (hp : p∈pairs (2*m+1)) (hq : q∈pairs (2*m+1)) :
    sumNat (S.halfLengths p) id=sumNat (S.halfLengths q) id := by
  obtain ⟨H,bound⟩ := max_exists (allStrings S) id
  have cap (v : Nat×Nat) (hv : v∈pairs (2*m+1)) (t : Nat) (ht : t∈S.halfLengths v) : t≤H :=
    bound t (List.mem_flatMap.mpr ⟨v,hv,ht⟩)
  have eq (j : Nat) : tail (S.halfLengths p) j=tail (S.halfLengths q) j :=
    (S.multiplicity _ hp _).symm.trans ((root_multiplicity_eq W _ _ hp hq _).trans (S.multiplicity _ hq _))
  have h := total_congr (List.range H) (fun r _=>congrArg (fun n : Nat=>(n:Int)) (eq (r+1)))
  rw [tails _ _ (cap p hp),tails _ _ (cap q hq)] at h
  exact Int.ofNat_inj.mp (((total_nat _ id).symm.trans h).trans (total_nat _ id))

private theorem root_moments (m : Nat) (hm : 2≤m) (W : CharacterData m) (S : RootStrings m W)
    (logConcave : HuhMatherneMeszarosStDizier m W) :
    ∃ k : Nat, sumNat (allStrings S) id=m*(2*m+1)*k ∧
      (sumNat (allStrings S) (fun k=>k*(k+1)):Int)*(zeroDim W:Int) ≤
        (m*(2*m+1):Nat)*(2*(k:Int)*k+2*(k:Int)*zeroDim W) := by
  let ps := pairs (2*m+1)
  let baseRoot : Nat×Nat := (0,1)
  have hr : baseRoot∈ps := List.mem_flatMap.mpr ⟨1,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨0,by decide,rfl⟩⟩
  let k := sumNat (S.halfLengths baseRoot) id
  have common (p : Nat×Nat) (hp : p∈ps) : sumNat (S.halfLengths p) id=k :=
    root_first_eq W S p baseRoot hp hr
  have eqfirst (x : List Nat) : total x (fun i=>(i:Int))=(sumNat x id:Int) := total_nat x id
  have eqsq (x : List Nat) : total x (fun n=>(n:Int)*(n+1))=(sumNat x (fun n=>n*(n+1)):Int) := by
    simpa [sumNat] using total_nat x (fun n=>n*(n+1))
  refine ⟨k,?_,?_⟩
  · have e : total ps (fun p=>total (S.halfLengths p) (fun i=>(i:Int)))=total ps (fun _=>(k:Int)) :=
      total_congr _ (fun p hp=>(eqfirst _).trans (congrArg (fun n : Nat=>(n:Int)) (common p hp)))
    rw [←total_flat,eqfirst,total_const] at e
    change (sumNat (allStrings S) id:Int)=(ps.length:Int)*k at e
    have count : ps.length=m*(2*m+1) := pairs_number m
    rw [count] at e
    exact Int.ofNat_inj.mp (by simpa using e)
  · let D := zeroDim W
    have row (p : Nat×Nat) (hp : p∈ps) : (D:Int)*total (S.halfLengths p) (fun n=>(n:Int)*(n+1)) ≤
        2*(k:Int)*k+2*(k:Int)*D := by
      have lc (j : Nat) : tail (S.halfLengths p) j*tail (S.halfLengths p) (j+2)≤
          tail (S.halfLengths p) (j+1)*tail (S.halfLengths p) (j+1) := by
        simpa only [tail,←S.multiplicity p hp] using logConcave p hp j
      have h := second_tail_bound (S.halfLengths p) lc
      rw [S.zeroMultiplicity p hp,eqfirst,common p hp] at h
      rw [Int.mul_comm]
      exact h
    have t := total_mono ps _ _ (fun p hp=>row p hp)
    rw [total_mul,←total_flat,eqsq,total_const,pairs_number] at t
    rw [Int.mul_comm]
    exact t

private theorem large_casimir (m : Nat) (hm : 4≤m) :
    (m*(2*m+1):Nat)*(2*m+1:Int) ≤ 4*casimir m := by
  rw [casimir_value m (by omega)]
  have a : (4:Int)≤m := by omega
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le hm
  rw [e]
  simp
  have h := Int.natCast_nonneg k
  have h2 := Int.mul_nonneg h h
  have h3 := Int.mul_nonneg h2 h
  grind

/-- Squared, denominator-free form of the two-sided N^(5/2) mean in
Lemma 7E.1. The histogram l has total count D and total charge J.
The root-pair count a=mN is Theta(N²). -/
theorem charge_mean_order (m : Nat) (large : 16≤m) (W : CharacterData m)
    (K : Nat→Nat) (F : Kostant.Formulas m W K) (S : RootStrings m W)
    (lc : HuhMatherneMeszarosStDizier m W) :
    ∃ l : List Nat, (∀ j,l.count j=K j) ∧ l.length=zeroDim W ∧
      (2*m+1)*(m*(2*m+1)*l.length)^2 ≤ 32*(sumNat l id)^2 ∧
      4*(sumNat l id)^2 ≤ (2*m+2)*(m*(2*m+1)*l.length)^2 := by
  obtain ⟨l,hist,size,first⟩ := Kostant.charge_profile m W K F S
  obtain ⟨k,common,bound⟩ := root_moments m (by omega) W S lc
  let N := 2*m+1
  let a := m*N
  let D := zeroDim W
  let J := sumNat l id
  let Z := sumNat (allStrings S) (fun k=>k*(k+1))
  have posA : 0<a := Nat.mul_pos (by omega) (by dsimp [N];omega)
  have posD : 0<D := by
    have lower := zero_bound m (by omega) W
    by_cases e : D=0
    · change _≤_*D at lower
      simp [e] at lower
    · omega
  have first' : J=a*k := first.trans common
  have cap := large_casimir m (by omega)
  have ce := casimir_identity W S
  change 2*(Z:Int)=casimir m*(D:Int) at ce
  change (a:Int)*(N:Int)≤4*casimir m at cap
  change (Z:Int)*(D:Int)≤(a:Int)*(2*(k:Int)*k+2*(k:Int)*D) at bound
  have nc := Int.mul_le_mul_of_nonneg_right cap (Int.natCast_nonneg D)
  have nc2 := Int.mul_le_mul_of_nonneg_right nc (Int.natCast_nonneg D)
  have eight := Int.mul_le_mul_of_nonneg_left bound (by decide : (0:Int)≤8)
  have left : (a:Int)*((N:Int)*D*D)≤(a:Int)*(16*(k:Int)*k+16*(k:Int)*D) := by
    calc (a:Int)*((N:Int)*D*D) ≤ (4*casimir m*(D:Int))*(D:Int) := by
            simpa [Int.mul_assoc] using nc2
         _ = 8*((Z:Int)*D) := by
            calc _ = 4*(casimir m*(D:Int))*(D:Int) := by grind
                 _ = _ := by rw [←ce];grind
         _ ≤ _ := Int.le_trans eight (Int.le_of_eq (by grind))
  have h := Int.le_of_mul_le_mul_left left (by omega : (0:Int)<a)
  have ratio : N*D*D ≤ 16*k*k+16*k*D := by exact_mod_cast h
  have sizeable : D≤k := by
    by_cases e : D≤k
    · exact e
    · have a1 := Nat.mul_le_mul_right k (show k≤D by omega)
      have a2 := Nat.mul_le_mul_left D (show k≤D by omega)
      have b : 16*k*k+16*k*D≤32*D*D := by
        have r := Nat.mul_le_mul_left 16 (Nat.le_trans a1 a2)
        have s := Nat.mul_le_mul_left 16 (show k*D≤D*D from Nat.mul_le_mul_right D (by omega))
        simp only [Nat.mul_assoc] at *; omega
      have v : 32*D*D<N*D*D := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (by dsimp [N];omega) posD) posD
      omega
  have kgrow := Nat.mul_le_mul_left (16*k) sizeable
  have b : N*D*D ≤ 32*k*k := by
    have e : 16*k*k+16*k*k=32*k*k := by grind
    omega
  have lower := Nat.mul_le_mul_left (a*a) b
  have CS := cauchy (allStrings S)
  rw [←first,count_strings m W S] at CS
  change J*J≤a*D*Z at CS
  have moment := casimir_moment m (by omega) W S
  change 4*Z≤a*(2*m+2)*D at moment
  have u := Nat.mul_le_mul_left 4 CS
  have uu := Nat.mul_le_mul_left (a*D) moment
  refine ⟨l,hist,size,?_,?_⟩
  · rw [size];change N*(a*D)^2≤32*J^2
    rw [first'];simpa [Nat.pow_succ,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using lower
  · rw [size];change 4*J^2≤(2*m+2)*(a*D)^2
    calc 4*J^2 ≤ (a*D)*(4*Z) := by simpa [Nat.pow_succ,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using u
         _ ≤ _ := by simpa [Nat.pow_succ,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using uu

end MuThree.Affine.Mean
