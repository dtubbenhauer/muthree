import MuThree.AnnularFaceTurns

/-! Exact first-return cycles on the radial bridges. They are computed
from their two incident swept rails. Different adjacent columns give
different bounded faces, and the partial path joins the two wrapping
sectors into a single four-bridge face. -/
set_option Elab.async false
namespace MuThree.Annular.Faces
open Leg

structure Wire where
  band : BandKind
  site : Nat
  rising : Bool
  deriving Repr,DecidableEq,Inhabited

def lowerRow (m:Nat) : BandKind→RowKind
  | .forward t=>.forward t
  | .lower=>.forward (m-2)
  | .upper=>.partialPath
  | .backward t=>.backward t
def upperRow (_:Nat) : BandKind→RowKind
  | .forward t=>.forward (t+1)
  | .lower=>.partialPath
  | .upper=>.backward 0
  | .backward t=>.backward (t+1)
def receive (m:Nat) (w:Wire) : RowKind×Node :=
  if w.rising then (upperRow m w.band,w.site,inward) else (lowerRow m w.band,w.site,outward)
def depart (m:Nat) (w:Wire) : RowKind×Node :=
  if w.rising then (lowerRow m w.band,w.site,outward) else (upperRow m w.band,w.site,inward)
def FirstReturn (m:Nat) (w v:Wire) : Prop :=
  (receive m w).1=(depart m v).1 ∧ Transit m (receive m w).1 (receive m w).2 (depart m v).2

def adjacent (active:Nat→Prop) (a b:Nat) :=
  a≠b ∧ active a ∧ active b ∧ ∀i,active i → ¬between a b i

private theorem same_band (m:Nat) (r:RowKind) (full:r≠.partialPath) (s:Leg) (a b:Nat)
    (adj:adjacent (fun i=>activeAt m r s i=true) a b) :
    match s with
    | inward=>Transit m r (a,inward) (b,inward)
    | outward=>Transit m r (b,outward) (a,outward) := by
  have nf:(r==.partialPath)=false:=beq_eq_false_iff_ne.mpr full
  obtain ⟨ne,ha,hb,none⟩:=adj
  cases s with
  | inward=>
    refine ⟨ha,by simp [blocker,startsEast,hb,nf],by simpa using ne,fun h=>(full h).elim,?_⟩
    rintro ⟨i,s⟩ pass
    cases s with
    | outward=>simp [blocker,startsEast,nf]
    | inward=>
      have p:railBetween (goForward r) inward a b inward i:=by simpa [crosses,startsEast,fromKey,railBetween] using pass
      have miss: activeAt m r inward i=false:=Bool.eq_false_iff.mpr (fun h=>none i h ((same_leg_arc _ _ ne i).mp p))
      simp [blocker,startsEast,miss]
  | outward=>
    refine ⟨hb,by simp [blocker,startsEast,ha,nf],by simpa using Ne.symm ne,fun h=>(full h).elim,?_⟩
    rintro ⟨i,s⟩ pass
    cases s with
    | inward=>simp [blocker,startsEast,nf]
    | outward=>
      have p:railBetween (goForward r) outward a b outward i:=by simpa [crosses,startsEast,nf,fromKey,railBetween] using pass
      have miss:activeAt m r outward i=false:=Bool.eq_false_iff.mpr (fun h=>none i h ((same_leg_arc _ _ ne i).mp p))
      simp [blocker,startsEast,miss,nf]

private theorem exists_f {m t a:Nat} (ht:t+3≤m) (ha:fActive m (t+1) a) :
    adjacent (fActive m (t+1)) a (fNext m t a) :=
  ⟨Ne.symm (f_adjacent ht ha).1,ha,(f_adjacent ht ha).2⟩
private theorem exists_b {m t a:Nat} (hm:4≤m) (ht:t+3≤m) (ha:bActive m (t+1) a) :
    adjacent (bActive m (t+1)) a (bNext m t a) :=
  ⟨Ne.symm (b_adjacent hm ht ha).1,ha,(b_adjacent hm ht ha).2⟩

theorem forward_turns {m t a:Nat} (ht:t+3≤m) (ha:fActive m (t+1) a) :
    let b:=fNext m t a
    FirstReturn m ⟨.forward t,a,true⟩ ⟨.forward t,b,false⟩ ∧ FirstReturn m ⟨.forward t,b,false⟩ ⟨.forward t,a,true⟩ := by
  have adj:=exists_f ht ha
  refine ⟨⟨rfl,same_band _ _ (by simp [receive,lowerRow,upperRow]) inward _ _ ?_⟩,⟨rfl,same_band _ _ (by simp [receive,lowerRow,upperRow]) outward _ _ ?_⟩⟩ <;>
    simpa only [receive,lowerRow,upperRow,Bool.false_eq_true,if_true,if_false,activeAt,decide_eq_true_eq] using adj

theorem backward_turns {m t a:Nat} (hm:4≤m) (ht:t+3≤m) (ha:bActive m (t+1) a) :
    let b:=bNext m t a
    FirstReturn m ⟨.backward t,a,true⟩ ⟨.backward t,b,false⟩ ∧ FirstReturn m ⟨.backward t,b,false⟩ ⟨.backward t,a,true⟩ := by
  have adj:=exists_b hm ht ha
  refine ⟨⟨rfl,same_band _ _ (by simp [receive,lowerRow,upperRow]) inward _ _ ?_⟩,⟨rfl,same_band _ _ (by simp [receive,lowerRow,upperRow]) outward _ _ ?_⟩⟩ <;>
    simpa only [receive,lowerRow,upperRow,Bool.false_eq_true,if_true,if_false,activeAt,decide_eq_true_eq] using adj

/-- The five ways the facial successor can traverse the partial sweep.
The variable-width empty part is tested at every possible station. -/
private theorem path_transits (m:Nat) (hm:4≤m) :
    (∀a,a+1<m → Transit m .partialPath (a,inward) (a+1,inward)) ∧
    (∀a,a<m → Transit m .partialPath (upEnd m a,outward) (a,outward)) ∧
    Transit m .partialPath (m-1,inward) (stop m,outward) ∧
    Transit m .partialPath (0,outward) (0,inward) := by
  have sp:=stop_range hm
  have pn:stop m≠0:=by omega
  have pe:m-1≠0:=by omega
  have small (p q:Node) (d:startsEast .partialPath p=true ∨ startsEast .partialPath p=false)
      (h:activeAt m .partialPath p.2 p.1=true ∧ blocker m .partialPath (startsEast .partialPath p) q=true ∧ p≠q ∧
        (if startsEast .partialPath p then fromKey .partialPath p<fromKey .partialPath q else fromKey .partialPath q<fromKey .partialPath p) ∧
        ∀(i:Nat) (s:Leg),crosses .partialPath (startsEast .partialPath p) p q (i,s) → blocker m .partialPath (startsEast .partialPath p) (i,s)=false) :
      Transit m .partialPath p q := ⟨h.1,h.2.1,h.2.2.1,fun _=>h.2.2.2.1,fun ⟨i,s⟩=>h.2.2.2.2 i s⟩
  constructor
  · intro a ha
    apply small _ _ (Or.inl rfl)
    have first:a+1≠0:=by omega
    by_cases z:a=0 <;>
      simp (disch:=omega) [show (outward==inward)=false by decide,activeAt,blocker,startsEast,fromKey,goForward,key,z,pn,first,if_pos,if_neg]
    all_goals (repeat' apply And.intro) <;> try omega
    all_goals intro i s;cases s <;> by_cases x:i=0 <;> by_cases v:i=stop m <;>
      simp (disch:=omega) [crosses,between,fromKey,goForward,key,activeAt,x,v,z,pn,if_pos,if_neg] <;> omega
  constructor
  · intro a ha
    have uk:a<upEnd m a:=by unfold upEnd;split <;> omega
    have un:upEnd m a≠0:=by omega
    apply small _ _ (Or.inr (by simp [startsEast,un]))
    by_cases z:a=0 <;> by_cases u:a+1<m <;>
      simp (disch:=omega) [show (outward==inward)=false by decide,activeAt,blocker,startsEast,fromKey,goForward,key,z,upEnd,u,pn,if_pos,if_neg]
    all_goals (repeat' apply And.intro) <;> try omega
    all_goals intro i s;cases s <;> by_cases x:i=0 <;> by_cases v:i=stop m <;>
      simp (disch:=omega) [crosses,between,fromKey,goForward,key,activeAt,x,v,z,pn,upEnd,u,if_pos,if_neg] <;> omega
  constructor
  · apply small _ _ (Or.inl rfl)
    simp (disch:=omega) [show (outward==inward)=false by decide,activeAt,blocker,startsEast,fromKey,goForward,key,pn,pe,if_pos,if_neg]
    all_goals (repeat' apply And.intro) <;> try omega
    all_goals intro i s;cases s <;> by_cases x:i=0 <;> by_cases v:i=stop m <;>
      simp (disch:=omega) [crosses,between,fromKey,goForward,key,activeAt,x,v,pn,pe,if_pos,if_neg] <;> omega
  · apply small _ _ (Or.inl rfl)
    simp (disch:=omega) [show (outward==inward)=false by decide,activeAt,blocker,startsEast,fromKey,goForward,key,pn,pe,if_pos,if_neg]
    all_goals (repeat' apply And.intro) <;> try omega
    all_goals intro i s;cases s <;> by_cases x:i=0 <;> by_cases v:i=stop m <;>
      simp (disch:=omega) [crosses,between,fromKey,goForward,key,activeAt,x,v,pn,pe,if_pos,if_neg] <;> omega

theorem lower_turns {m a:Nat} (hm:4≤m) (ha:a+1<m) :
    FirstReturn m ⟨.lower,a,true⟩ ⟨.lower,a+1,false⟩ ∧ FirstReturn m ⟨.lower,a+1,false⟩ ⟨.lower,a,true⟩ := by
  refine ⟨⟨rfl,(path_transits m hm).1 a ha⟩,⟨rfl,same_band _ _ (by simp [receive,lowerRow,upperRow]) outward _ _ ?_⟩⟩
  simp only [receive,lowerRow,upperRow,Bool.false_eq_true,if_true,if_false,activeAt,decide_eq_true_eq,adjacent,fActive]
  refine ⟨by first | omega | simp,by first | omega | simp,by first | omega | simp,?_⟩
  intro i;unfold between;split <;> omega

theorem upper_turns {m a:Nat} (hm:4≤m) (ha:a<m) :
    FirstReturn m ⟨.upper,a,true⟩ ⟨.upper,upEnd m a,false⟩ ∧ FirstReturn m ⟨.upper,upEnd m a,false⟩ ⟨.upper,a,true⟩ := by
  refine ⟨⟨rfl,same_band _ _ (by simp [receive,lowerRow,upperRow]) inward _ _ ?_⟩,⟨rfl,(path_transits m hm).2.1 a ha⟩⟩
  have sp:=stop_range hm
  simp only [receive,lowerRow,upperRow,Bool.false_eq_true,if_true,if_false,activeAt,decide_eq_true_eq,adjacent,bActive,Nat.add_zero,upEnd]
  split <;> refine ⟨by first | omega | simp,by first | omega | simp,by first | omega | simp,?_⟩ <;> intro i <;> unfold between <;> split <;> omega

theorem mixed_turns {m:Nat} (hm:4≤m) :
    FirstReturn m ⟨.lower,m-1,true⟩ ⟨.upper,stop m,true⟩ ∧
    FirstReturn m ⟨.upper,stop m,true⟩ ⟨.upper,0,false⟩ ∧
    FirstReturn m ⟨.upper,0,false⟩ ⟨.lower,0,false⟩ ∧
    FirstReturn m ⟨.lower,0,false⟩ ⟨.lower,m-1,true⟩ := by
  refine ⟨⟨rfl,(path_transits m hm).2.2.1⟩,⟨rfl,same_band _ _ (by simp [receive,lowerRow,upperRow]) inward _ _ ?_⟩,
    ⟨rfl,(path_transits m hm).2.2.2⟩,⟨rfl,same_band _ _ (by simp [receive,lowerRow,upperRow]) outward _ _ ?_⟩⟩
  · have sp:=stop_range hm
    simp only [receive,lowerRow,upperRow,Bool.false_eq_true,if_true,if_false,activeAt,decide_eq_true_eq,adjacent,bActive,Nat.add_zero]
    refine ⟨by first | omega | simp,by first | omega | simp,by first | omega | simp,?_⟩
    intro i;unfold between;split <;> omega
  · simp only [receive,lowerRow,upperRow,Bool.false_eq_true,if_true,if_false,activeAt,decide_eq_true_eq,adjacent,fActive]
    refine ⟨by first | omega | simp,by first | omega | simp,by first | omega | simp,?_⟩
    intro i;unfold between;split <;> omega

end MuThree.Annular.Faces
