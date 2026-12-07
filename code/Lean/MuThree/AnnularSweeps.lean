import MuThree.AnnularTransport
import MuThree.NearWeight

/-! Full transfer word in Appendix B. Interior runs stop exactly at the
change of the printed thickness. Seam transfers shift all moving labels.
No finite-rank extrapolation enters these identities. -/
namespace MuThree.Annular

def lastPos (m : Nat) := 2*m-2
def pause (m : Nat) := lastPos m-m%2

def forwardFrame (m t : Nat) : State := fun i =>
  if i=0 then block 0 m else if m-1-t<i ∧ i<m then block ((i:Int)+1-m) 1 else vacant

def forwardState (m t : Nat) :=
  deposit (forwardFrame m t) 0 (-(t:Int)) (m+1-t)

def forwardSweep (m t : Nat) (s : State) :=
  let dropAt := m-1-t
  let first := forwardRun s 0 dropAt (m+1-t)
  let second := forwardRun first dropAt (lastPos m-dropAt) (m-t)
  transfer true (lastPos m) 0 (m-t) (-1) second

private theorem forward_ready {m t : Nat} (i : Nat) :
    Eligible true (forwardFrame m t i) (-(t:Int)) := by
  unfold forwardFrame
  split
  · apply block_eligible <;> simp <;> omega
  · split
    · apply block_eligible <;> simp <;> omega
    · exact vacant_eligible _ _

private theorem forward_store {m t : Nat} (h : t+2≤m) :
    deposit (forwardFrame m t) (m-1-t) (-(t:Int)) 1 = forwardFrame m (t+1) := by
  funext i
  unfold deposit forwardFrame
  by_cases eq : i=m-1-t
  · subst i; simp [show m-1-t ≠ 0 by omega,show m-1-(t+1)<m-1-t by omega,
      show m-1-t<m by omega,show ((m-1-t:Nat):Int)+1-m= -(t:Int) by omega]
  · by_cases z : i=0
    · simp [z,show 0≠m-1-t by omega]
    · have same : (m-1-t<i ∧ i<m) ↔ (m-1-(t+1)<i ∧ i<m) := by omega
      simp [eq,z,same]

theorem forward_sweep (m t : Nat) (ht : t+2≤m) :
    forwardSweep m t (forwardState m t)=forwardState m (t+1) := by
  let h := m-1-t
  have hh : h≤lastPos m := by dsimp [h,lastPos]; omega
  have first := forward_run (forwardFrame m t) 0 h (m+1-t) (-(t:Int))
    (fun i _ _ => forward_ready i)
  rw [Nat.zero_add] at first
  have remain (i : Nat) (hi : h≤i) : Eligible true (forwardFrame m (t+1) i) (-(t:Int)) := by
    unfold forwardFrame
    split
    · apply block_eligible <;> simp <;> omega
    · split
      · apply block_eligible <;> simp <;> dsimp [h] at hi <;> omega
      · exact vacant_eligible _ _
  have splitCap : m+1-t=1+(m-t) := by omega
  unfold forwardSweep forwardState
  change transfer true _ _ _ _ (forwardRun (forwardRun _ 0 h _) h _ _)=_
  rw [first,splitCap,deposit_split,show deposit (forwardFrame m t) h (-(t:Int)) 1=_ from forward_store ht]
  rw [forward_run _ _ _ _ _ (fun i a _=>remain i a),show h+(lastPos m-h)=lastPos m by omega,
      homogeneous _ _ (by unfold lastPos;omega) (remain _ hh)]
  have e : -(t:Int)+ -1= -((t+1:Nat):Int) := by omega
  rw [e,show m+1-(t+1)=m-t by omega]

def initial (m : Nat) : State := fun i => if i=0 then block 0 (2*m+1) else vacant

private theorem start (m : Nat) : forwardState m 0=initial m := by
  funext i
  by_cases z : i=0
  · subst i; simp only [forwardState,forwardFrame,deposit,initial,ite_true,Nat.sub_zero,Int.natCast_zero,Int.neg_zero]
    rw [←block_add]; congr 1; omega
  · simp [forwardState,forwardFrame,initial,deposit,z,show ¬(m-1<i ∧ i<m) by omega]

def forwardSweeps (m : Nat) : Nat → State
  | 0 => initial m
  | t+1 => forwardSweep m t (forwardSweeps m t)

theorem after_forward (m n : Nat) (bound : n+1≤m) : forwardSweeps m n = forwardState m n := by
  induction n with
  | zero => exact (start m).symm
  | succ n ih => rw [forwardSweeps,ih (by omega),forward_sweep _ _ (by omega)]

def partialSweep (m : Nat) (s : State) := forwardRun s 0 (pause m) 1

/-- The background for backward sweep t. The extreme negative period
left by the partial sweep stays at position pause m. -/
def backFrame (m t : Nat) : State := fun i =>
  let p := if i=0 then block (1-(m:Int)) 1 else
    if 1≤i ∧ i<m+t then block ((i:Int)+1-m) 1 else vacant
  if i=pause m then plus p (block (1-(m:Int)) 1) else p

def backState (m t : Nat) := deposit (backFrame m t) 0 (t:Int) (m-t)

private theorem pause_range (m : Nat) (hm : 2≤m) : m ≤ pause m ∧ pause m≤lastPos m := by
  unfold pause lastPos; omega

private def partialFrame (m : Nat) := deposit (forwardFrame m (m-1)) 0 (1-(m:Int)) 1

private theorem partial_ready (m i : Nat) (hm : 2≤m) : Eligible true (partialFrame m i) (1-(m:Int)) := by
  unfold partialFrame deposit forwardFrame
  by_cases z : i=0
  · subst i; simp only [ite_true]
    apply plus_eligible <;> apply block_eligible <;> simp <;> omega
  · simp only [if_neg z]
    split
    · apply block_eligible <;> simp <;> omega
    · exact vacant_eligible _ _

theorem after_partial (m : Nat) (hm : 2≤m) :
    partialSweep m (forwardSweeps m (m-1))=backState m 0 := by
  rw [after_forward _ _ (by omega)]
  have s : forwardState m (m-1)=deposit (partialFrame m) 0 (1-(m:Int)) 1 := by
    unfold forwardState partialFrame
    rw [show -((m-1:Nat):Int)=1-(m:Int) by omega,show m+1-(m-1)=1+1 by omega,deposit_split]
  rw [partialSweep,s,forward_run _ _ _ _ _ (fun i _ _=>partial_ready m i hm),Nat.zero_add]
  have hp := pause_range m hm
  funext i
  by_cases z : i=0
  · subst i
    simp [backState,backFrame,partialFrame,forwardFrame,deposit,show 0≠pause m by omega,plus_comm]
  · by_cases q : i=pause m
    · subst i
      simp [backState,backFrame,partialFrame,forwardFrame,deposit,z,show ¬(pause m<m) by omega]
    · have pred : (m-1-(m-1)<i ∧ i<m) ↔ (1≤i ∧ i<m+0) := by omega
      simp [backState,backFrame,partialFrame,forwardFrame,deposit,z,q,Nat.one_le_iff_ne_zero,show 0<i by omega]

def backwardSweep (m t : Nat) (s : State) :=
  let high := lastPos m
  let dropAt := m+t
  let first := transfer false 0 high (m-t) 1 s
  let toDrop := backwardRun first high (high-dropAt) (m-t)
  backwardRun toDrop dropAt dropAt (m-1-t)

private theorem back_ready {m t : Nat} (hm : 2≤m) (i : Nat) :
    Eligible false (backFrame m t i) (t:Int) := by
  have base : Eligible false
      (if i=0 then block (1-(m:Int)) 1 else
        if 1≤i ∧ i<m+t then block ((i:Int)+1-m) 1 else vacant) (t:Int) := by
    split
    · apply block_eligible <;> simp <;> omega
    · split
      · apply block_eligible <;> simp <;> omega
      · exact vacant_eligible _ _
  by_cases h : i=pause m
  · simp only [backFrame,h,ite_true] at base ⊢
    apply plus_eligible base; apply block_eligible <;> simp <;> omega
  · simpa only [backFrame,if_neg h] using base

private theorem back_store {m t : Nat} (hm : 2≤m) :
    deposit (backFrame m t) (m+t) ((t:Int)+1) 1=backFrame m (t+1) := by
  funext i
  by_cases eq : i=m+t
  · subst i
    have hn : m+t≠0 := by omega
    have ha : ((m+t:Nat):Int)+1-m=(t:Int)+1 := by omega
    by_cases q : m+t=pause m
    all_goals simp only [deposit,backFrame,ite_true,if_neg hn,if_neg (show ¬(1≤m+t ∧ m+t<m+t) by omega),
      if_pos (show 1≤m+t ∧ m+t<m+(t+1) by omega),ha]
    · rw [if_pos q,if_pos q,vacant_plus,plus_comm]
    · rw [if_neg q,if_neg q,vacant_plus]
  · have same : (1≤i ∧ i<m+t) ↔ (1≤i ∧ i<m+(t+1)) := by omega
    simp [deposit,backFrame,eq,same]

theorem backward_sweep (m t : Nat) (h : t+2≤m) : backwardSweep m t (backState m t)=backState m (t+1) := by
  let hi := lastPos m
  let atSite := m+t
  have le : atSite≤hi := by dsimp [atSite,hi,lastPos];omega
  have base (i : Nat) : Eligible false (backFrame m t i) ((t:Int)+1) := by
    have ok := back_ready (t:=t) (m:=m) (by omega) i
    exact ⟨ok.1,fun j jh=>ok.2 j (by omega)⟩
  unfold backwardSweep backState
  dsimp only
  rw [homogeneous (s:=backFrame m t) (src:=0) (dst:=lastPos m) (m-t) 1 (by unfold lastPos;omega) (back_ready (by omega) 0)]
  change backwardRun (backwardRun _ hi (hi-atSite) _) atSite atSite _=_
  rw [backward_run _ _ _ _ _ (by omega) (fun i _ _=>base i),show hi-(hi-atSite)=atSite by omega]
  rw [show m-t=1+(m-1-t) by omega,deposit_split,show deposit (backFrame m t) atSite ((t:Int)+1) 1=_ from back_store (by omega)]
  have eqn : (t:Int)+1=((t+1:Nat):Int) := by omega
  rw [eqn,backward_run _ _ _ _ _ (by omega) (fun i _ _ => back_ready (by omega) i),Nat.sub_self,
      show m-1-t=m-(t+1) by omega]

def backwardSweeps (m : Nat) : Nat → State
  | 0 => partialSweep m (forwardSweeps m (m-1))
  | t+1 => backwardSweep m t (backwardSweeps m t)

theorem after_backward (m n : Nat) (hm : 2≤m) (bound : n+1≤m) :
    backwardSweeps m n = backState m n := by
  induction n with
  | zero => exact after_partial m hm
  | succ n ih => rw [backwardSweeps,ih (by omega),backward_sweep _ _ (by omega)]

end MuThree.Annular
