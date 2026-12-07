import MuThree.AffinePairChoices

namespace MuThree.Affine.PairedChoices

noncomputable def trigger (choice : Nat→Nat→Bool) (i : Nat) : Nat := by
  classical
  exact if (i%2=1 ∧ 3≤i) ∨ (i%2=0 ∧ hasDown choice i) then 1 else 0

noncomputable def accum (m : Nat) (choice : Nat→Nat→Bool) : Nat→Nat
  | 0 => 0
  | i+1 => accum m choice i + (2*m+1-(i+1))*trigger choice (i+1)

private theorem counted (m : Nat) (hm : 2≤m) (choice : Nat→Nat→Bool) {i n cost : Nat} {rows : List Nat}
    (s : ChargeScan m (paired choice) i rows n cost) (pos : 0<i) (stop : i+n≤2*m+1) :
    cost+accum m choice (i-1)=accum m choice (i+n-1) := by
  induction s with
  | stop => simp
  | @next i n cost step scan ih =>
    have ⟨eq,cap⟩ := paired_wrap_iff m hm choice pos (by omega) step
    have rep : wraps step.pairs=trigger choice i := by
      unfold trigger;split
      · exact eq.mpr ‹_›
      · have h : wraps step.pairs≠1 := fun e=>‹¬ _› (eq.mp e)
        omega
    have e := ih (by omega) (by omega)
    have a : accum m choice i=accum m choice (i-1)+(2*m+1-i)*trigger choice i := by
      cases i with
      | zero => omega
      | succ i => rfl
    simp only [Nat.add_sub_cancel] at e
    rw [rep,show i+(n+1)-1=i+1+n-1 by omega]
    omega

private theorem same_to (m : Nat) (a b : Nat→Nat→Bool) (endRow : Nat)
    (same : ∀i≤endRow,∀r,a i r=b i r) : accum m a endRow=accum m b endRow := by
  induction endRow with
  | zero => rfl
  | succ n ih =>
    have eq : a (n+1)=b (n+1) := funext (same (n+1) (Nat.le_refl _))
    have d : hasDown a (n+1) ↔ hasDown b (n+1) := by unfold hasDown;rw [eq]
    simp only [accum,ih (fun i hi=>same i (by omega)),trigger]
    rw [propext d]

private theorem below (m : Nat) (bits : Fin (n+1)→Bool) (prev : Selection n) :
    accum m (choose (.row bits prev)) (2*n+4)=accum m (choose prev) (2*n+4) :=
  same_to m _ _ _ (by intro i hi r;simp [choose,show i≠2*n+6 by omega])

def evenCost (N : Nat) : {n : Nat}→Selection n→Nat
  | _,.empty => 0
  | n+1,.row bits prev => evenCost N prev + if bad bits then N-(2*n+6) else 0

private theorem total_cost (m n : Nat) (x : Selection n) (small : n+2≤m) :
    accum m (choose x) (2*n+4)=(n+1)*(2*m-2-n)+evenCost (2*m+1) x := by
  induction x with
  | empty =>
    have no (i : Nat) : ¬hasDown (choose Selection.empty) i := by simp [hasDown,choose]
    simp [accum,trigger,no,evenCost]
  | @row n bits prev ih =>
    have lo := ih (by omega)
    let b := choose (Selection.row bits prev)
    have odd : trigger b (2*n+5)=1 := by simp [trigger,show (2*n+5)%2=1 by omega,show 3≤2*n+5 by omega]
    have even : trigger b (2*n+6)=if bad bits then 1 else 0 := by
      simp [b,trigger,show (2*n+6)%2=0 by omega,bad_iff]
    rw [show 2*(n+1)+4=(2*n+4)+1+1 by omega,accum,accum,below,lo]
    change _+_ * trigger b (2*n+5) + _ * trigger b (2*n+6) = _
    rw [odd,even,evenCost]
    have algebra : (n+1)*(2*m-2-n)+(2*m+1-(2*n+5))=(n+1+1)*(2*m-2-(n+1)) := by
      have e : 2*m-2-n=(2*m-2-(n+1))+1 := by omega
      let k := 2*m-2-(n+1)
      have t : 2*m+1-(2*n+5)+(n+1)=k := by dsimp [k];omega
      change (n+1)*(2*m-2-n)+(2*m+1-(2*n+5))=(n+1+1)*k
      change 2*m-2-n=k+1 at e
      rw [e,Nat.mul_add,Nat.mul_one,Nat.add_mul (n+1) 1 k,Nat.one_mul];omega
    by_cases h : bad bits <;> simp [h] <;> omega

theorem selection_charge (m : Nat) (hm : 2≤m) (x : Selection (m-2)) :
    InChargeClass m (filling m (paired (choose x))) (m*(m-1)+evenCost (2*m+1) x) := by
  let w := paired (choose x)
  obtain ⟨cost,scan⟩ := scan_exists m hm w (i:=1) (n:=2*m) (by omega) (by omega)
    (occurrences m w 1 (2*m+1)) (List.Perm.refl _)
  have charge := counted m hm (choose x) scan (by omega) (by omega)
  have total := total_cost m (m-2) x (by omega)
  rw [show 2*(m-2)+4=2*m by omega,show m-2+1=m-1 by omega,show 2*m-2-(m-2)=m by omega,Nat.mul_comm (m-1) m] at total
  simp [accum] at charge
  have score : cost=m*(m-1)+evenCost (2*m+1) x := by
    rw [←total,charge]
  refine ⟨filling_range m hm w,filling_rows m hm w,filling_columns m hm w,?_,?_⟩
  · intro i hi ht
    rw [positions_eq m hm w hi ht (Nat.le_refl _),occurrence_length m hm w hi ht]
  · rw [positions_eq m hm w (show 0<1 by omega) (by omega) (Nat.le_refl _),←score]
    exact scan_of_walk m hm w scan (by omega) (by omega)

end MuThree.Affine.PairedChoices
