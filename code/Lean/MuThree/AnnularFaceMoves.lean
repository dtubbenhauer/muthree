import MuThree.AnnularFaceGeometry

/-! Source and target valencies of every individual move of the literal
Appendix B word. The prefix states here use the actual transfer with
its printed thickness, including the seam and the partial reversal. -/
set_option Elab.async false
namespace MuThree.Annular.Faces
open MuThree.Annular

def fDrop (m t:Nat) := m-1-t
def fAmt (m t i:Nat) := m-t+(if i<fDrop m t then 1 else 0)
def fDst (m i:Nat) := if i=lastPos m then 0 else i+1
def fPrefix (m t i:Nat) : State :=
  if i≤fDrop m t then forwardRun (forwardState m t) 0 i (m+1-t)
  else forwardRun (forwardRun (forwardState m t) 0 (fDrop m t) (m+1-t))
    (fDrop m t) (i-fDrop m t) (m-t)

private theorem f_ok {m t:Nat} (i:Nat) : Eligible true (forwardFrame m t i) (-(t:Int)) := by
  unfold forwardFrame
  split
  · apply block_eligible <;> simp <;> omega
  · split
    · apply block_eligible <;> simp <;> omega
    · exact vacant_eligible _ _

private theorem added_ok {f:Bool} {st:State} {a:Int} (h:∀i,Eligible f (st i) a) (site i:Nat) :
    Eligible f (deposit st site a 1 i) a := by
  by_cases e:i=site
  · simp only [deposit,if_pos e]
    exact plus_eligible (h _) (block_eligible (f:=f) 1 (by cases f <;> simp))
  · simpa only [deposit,if_neg e] using h i

private theorem f_prefix_state {m t i:Nat} (h:t+2≤m) :
    fPrefix m t i=if i≤fDrop m t then deposit (forwardFrame m t) i (-(t:Int)) (m+1-t) else
      deposit (deposit (forwardFrame m t) (fDrop m t) (-(t:Int)) 1) i (-(t:Int)) (m-t) := by
  unfold fPrefix forwardState
  split
  · rw [forward_run _ _ _ _ _ (fun j _ _=>f_ok j),Nat.zero_add]
  next h' =>
    rw [forward_run _ _ _ _ _ (fun j _ _=>f_ok j),Nat.zero_add]
    have cut:m+1-t=1+(m-t):=by omega
    rw [cut,deposit_split,forward_run _ _ _ _ _ (fun j _ _=>added_ok f_ok _ j)]
    rw [show fDrop m t+(i-fDrop m t)=i by omega]

theorem forward_move_valencies (m t i:Nat) (h:t+2≤m) (bound:i≤lastPos m) :
    let s:=fPrefix m t i
    0<fAmt m t i ∧ fAmt m t i≤(s i).mass ∧
    (fAmt m t i<(s i).mass ↔ fActive m (t+1) i) ∧
    (0<(s (fDst m i)).mass ↔ fActive m t (fDst m i)) := by
  have val:=f_occupancy m t i (by omega) |>.1
  have dst:=f_occupancy m t (fDst m i) (by omega) |>.1
  have non:i≠fDst m i:=by unfold fDst lastPos;split <;> omega
  have drop:fDrop m t≠0:=by unfold fDrop;omega
  dsimp only
  rw [f_prefix_state h]
  by_cases first:i≤fDrop m t
  · rw [if_pos first]
    simp only [deposit,if_pos rfl,if_true,if_neg (Ne.symm non),plus,block]
    unfold fAmt fDrop fActive at *
    split <;> omega
  · rw [if_neg first]
    have apart:fDst m i≠fDrop m t:=by unfold fDst;split <;> omega
    simp only [deposit,if_pos rfl,if_true,if_neg (Ne.symm non),if_neg apart,if_neg (show i≠fDrop m t by omega),plus,block]
    unfold fAmt fDrop fActive at *
    split <;> omega

def pFrame (m:Nat) := deposit (forwardFrame m (m-1)) 0 (1-(m:Int)) 1
def pPrefix (m i:Nat) := forwardRun (forwardSweeps m (m-1)) 0 i 1

private theorem p_ok (m i:Nat) (hm:2≤m) : Eligible true (pFrame m i) (1-(m:Int)) := by
  unfold pFrame forwardFrame deposit
  by_cases z:i=0
  · subst i;simp only [if_true]
    apply plus_eligible <;> apply block_eligible <;> simp <;> omega
  · simp only [if_neg z]
    split
    · apply block_eligible <;> simp <;> omega
    · exact vacant_eligible _ _

theorem partial_move_valencies (m i:Nat) (hm:4≤m) (hi:i<stop m) :
    1≤(pPrefix m i i).mass ∧ (1<(pPrefix m i i).mass ↔ i<m) ∧
    (0<(pPrefix m i (i+1)).mass ↔ i+1<m) := by
  have start:=after_forward m (m-1) (by omega)
  have fresh:forwardState m (m-1)=deposit (pFrame m) 0 (1-(m:Int)) 1:=by
    unfold forwardState pFrame
    rw [show -((m-1:Nat):Int)=1-(m:Int) by omega,show m+1-(m-1)=1+1 by omega,deposit_split]
  unfold pPrefix
  rw [start,fresh,forward_run _ _ _ _ _ (fun j _ _=>p_ok m j (by omega)),Nat.zero_add]
  unfold pFrame deposit forwardFrame
  by_cases z:i=0 <;> by_cases x:i<m <;> by_cases a:i+1<m <;>
    simp (disch:=omega) [z,x,a,plus,block,vacant,if_pos,if_neg] <;> omega

def bDrop (m t:Nat) := m+t
def bAmt (m t i:Nat) := m-1-t+(if m+t≤i then 1 else 0)
def bSrc (m i:Nat) := if i=lastPos m then 0 else i+1

def bPrefix (m t i:Nat) : State :=
  if i=lastPos m then backState m t else
    let h:=lastPos m
    let d:=bDrop m t
    let seam:=transfer false 0 h (m-t) 1 (backState m t)
    if d≤i+1 then backwardRun seam h (h-(i+1)) (m-t)
    else backwardRun (backwardRun seam h (h-d) (m-t)) d (d-(i+1)) (m-1-t)

private theorem b_ok (m t i:Nat) (hm:2≤m) : Eligible false (backFrame m t i) (t:Int) := by
  have base : Eligible false
      (if i=0 then block (1-(m:Int)) 1 else
        if 1≤i ∧ i<m+t then block ((i:Int)+1-m) 1 else vacant) (t:Int) := by
    split
    · apply block_eligible <;> simp <;> omega
    · split
      · apply block_eligible <;> simp <;> omega
      · exact vacant_eligible _ _
  by_cases h:i=pause m
  · simp only [backFrame,h,if_true] at base ⊢
    exact plus_eligible base (block_eligible (f:=false) 1 (by simp;omega))
  · simpa only [backFrame,if_neg h] using base

private theorem b_prefix_state {m t i:Nat} (h:t+2≤m) (valid:i≤lastPos m) :
    bPrefix m t i=if i=lastPos m then backState m t else
      if bDrop m t≤i+1 then deposit (backFrame m t) (i+1) ((t:Int)+1) (m-t) else
        deposit (deposit (backFrame m t) (bDrop m t) ((t:Int)+1) 1) (i+1) ((t:Int)+1) (m-1-t) := by
  by_cases first:i=lastPos m
  · simp [bPrefix,first]
  have hi:i+1≤lastPos m:=by omega
  have bound:bDrop m t≤lastPos m:=by unfold bDrop lastPos;omega
  have nonzero:0≠lastPos m:=by unfold lastPos;omega
  have orig (j:Nat) := b_ok m t j (by omega)
  have base (j:Nat): Eligible false (backFrame m t j) ((t:Int)+1):=by
    exact ⟨(orig j).1,fun k hk=>(orig j).2 k (by omega)⟩
  simp only [bPrefix,if_neg first,backState,homogeneous (s:=backFrame m t) (src:=0) (dst:=lastPos m) (m-t) 1 nonzero (orig 0)]
  split
  · rw [backward_run _ _ _ _ _ (by omega) (fun j _ _=>base j),show lastPos m-(lastPos m-(i+1))=i+1 by omega]
  next passed=>
    rw [backward_run _ _ _ _ _ (by omega) (fun j _ _=>base j),show lastPos m-(lastPos m-bDrop m t)=bDrop m t by omega,
      show m-t=1+(m-1-t) by omega,deposit_split,
      backward_run _ _ _ _ _ (by omega) (fun j _ _=>added_ok base _ j),show bDrop m t-(bDrop m t-(i+1))=i+1 by omega]

theorem backward_move_valencies (m t i:Nat) (h:t+2≤m) (bound:i≤lastPos m) :
    let s:=bPrefix m t i
    0<bAmt m t i ∧ bAmt m t i≤(s (bSrc m i)).mass ∧
    (bAmt m t i<(s (bSrc m i)).mass ↔ bActive m (t+1) (bSrc m i)) ∧
    (0<(s i).mass ↔ bActive m t i) := by
  have a:=(b_occupancy m t (bSrc m i) (by omega)).1
  have b:=(b_occupancy m t i (by omega)).1
  have non:i≠bSrc m i:=by unfold bSrc lastPos;split <;> omega
  have d:bDrop m t≤lastPos m:=by unfold bDrop lastPos;omega
  dsimp only
  rw [b_prefix_state h bound]
  by_cases first:i=lastPos m
  · rw [if_pos first];unfold backState bSrc at *;rw [if_pos first] at *
    simp only [deposit,if_true,if_neg (show i≠0 by unfold lastPos at first;omega),plus,block]
    unfold bAmt bDrop bActive at *;split <;> omega
  · rw [if_neg first]
    unfold bSrc at *;rw [if_neg first] at *
    by_cases high:bDrop m t≤i+1
    · rw [if_pos high];simp only [deposit,if_true,if_neg non,plus,block]
      unfold bAmt bDrop bActive at *;split <;> omega
    · rw [if_neg high]
      have e:i+1≠bDrop m t:=by omega
      have f:i≠bDrop m t:=by omega
      simp only [deposit,if_true,if_neg e,if_neg f,if_neg non,plus,block]
      unfold bAmt bDrop bActive at *;split <;> omega

end MuThree.Annular.Faces
