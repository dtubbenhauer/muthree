import MuThree.AffineKostantMoment

namespace MuThree.Affine.Mean

open Kostant

/-- The finite-type weight multiplicities along root directions are the
same because permutations of the coordinates preserve the character. -/
theorem root_multiplicity_eq (W : CharacterData m) (p q : Nat×Nat) (hp : p∈pairs (2*m+1))
    (hq : q∈pairs (2*m+1)) (j : Nat) :
    W.mult (rootWeight (2*m+1) p j) = W.mult (rootWeight (2*m+1) q j) := by
  apply W.symmetry
  apply List.perm_iff_count.mpr
  intro x
  let N := 2*m+1
  let f := fun t : Int=>if t=x then (1:Int) else 0
  have formula (v : Nat×Nat) (hv : v∈pairs (2*m+1)) :
      ((rootWeight N v j).count x:Int)=(N:Int)*f 0+(f (j:Int)-f 0)+(f (-(j:Int))-f 0) := by
    obtain ⟨lt,bt⟩ := pair_valid hv
    let a : Fin N := ⟨v.1,by omega⟩
    let b : Fin N := ⟨v.2,bt⟩
    let val (i : Fin N) : Int := (if i.val=v.1 then (j:Int) else 0) - (if i.val=v.2 then (j:Int) else 0)
    have term (i : Fin N) : f (val i) = (f 0 + (if i=a then f j-f 0 else 0))+
        (if i=b then f (-(j:Int))-f 0 else 0) := by
      by_cases u : i.val=v.1
      · have ne : i.val≠v.2 := by omega
        have eq : i=a := Fin.ext u
        have bad : i≠b := fun e=>ne (congrArg Fin.val e)
        simp only [val,if_pos u,if_neg ne,Int.sub_zero,if_pos eq,if_neg bad];omega
      · by_cases w : i.val=v.2
        · have eq : i=b := Fin.ext w
          have bad : i≠a := fun e=>u (congrArg Fin.val e)
          simp only [val,if_neg u,if_pos w,Int.zero_sub,if_neg bad,if_pos eq,Int.add_zero];omega
        · have bad : i≠a := fun e=>u (congrArg Fin.val e)
          have bad' : i≠b := fun e=>w (congrArg Fin.val e)
          simp [val,u,w,bad,bad']
    have h := count_weighted (rootWeight N v j) (fun t=>t==x) 1
    simp only [Int.one_mul,beq_iff_eq,←List.count_eq_countP] at h
    change ((rootWeight N v j).count x:Int)=total ((List.finRange N).map val) f at h
    rw [h,total_map,total_congr _ (fun i _=>term i),total_add,total_add,total_const,fin_single,fin_single,List.length_finRange]
  have e := (formula p hp).trans (formula q hq).symm
  exact Int.ofNat_inj.mp e

/-- Adjacent log-concavity and decreasing support imply the multiplicative
tail bound used in §7E, with integer multiplicities throughout. -/
theorem tail_submultiplicative (A : Nat→Nat) (decreasing : ∀ n,A (n+1)≤A n)
    (lc : ∀ n,A n*A (n+2)≤A (n+1)*A (n+1)) (i j : Nat) :
    A (i+j)*A 0≤A i*A j := by
  have cancel {a b k : Nat} (positive : 0<k) (h : a*k≤b*k) : a≤b := Nat.le_of_mul_le_mul_right h positive
  have slope (u v : Nat) (h : v≤u) : A (u+1)*A v≤A u*A (v+1) := by
    induction u with
    | zero =>
      have e : v=0 := by omega
      subst v
      exact Nat.le_of_eq (Nat.mul_comm _ _)
    | succ u ih =>
      by_cases eq : v=u+1
      · subst v; exact Nat.le_of_eq (Nat.mul_comm _ _)
      · have small := ih (by omega)
        by_cases zero : A (u+1)=0
        · have z := decreasing (u+1)
          have z' : A (u+1+1)=0 := by omega
          simp [z']
        · apply cancel (k:=A (u+1)) (by omega)
          have a := Nat.mul_le_mul_left (A (u+2)) small
          have b := Nat.mul_le_mul_right (A (v+1)) (lc u)
          simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using
            (Nat.le_trans a (by simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using b))
  induction j with
  | zero => simp
  | succ j ih =>
    have localSlope := slope (i+j) j (by omega)
    by_cases z : A j=0
    · have mono (n k : Nat) : A (n+k)≤A n := by
        induction k with
        | zero => simp
        | succ k ih => exact Nat.le_trans (decreasing (n+k)) ih
      have e := mono j (i+1)
      have zero : A (i+(j+1))=0 := by rw [show i+(j+1)=j+(i+1) by omega];omega
      simp [zero]
    · apply cancel (k:=A j) (by omega)
      have a := Nat.mul_le_mul_right (A 0) localSlope
      have b := Nat.mul_le_mul_right (A (j+1)) ih
      simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using
        (Nat.le_trans a (by simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using b))

end MuThree.Affine.Mean
