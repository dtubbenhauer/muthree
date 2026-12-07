import MuThree.AnnularFaceArcs

/-! Reversal across the literal partial transfer path. It begins with a
split at 0, traverses stations 1 through m−1, then ends at the former
vacancy p. Its strand to the outgoing vertical at each end has no
trivalent corner. The gap over its missing return arc straddles both
full rails. -/
set_option Elab.async false
namespace MuThree.Annular.Faces
open Leg

def partialIn (m i:Nat) := i<m
def partialOut (m i:Nat) := 0<i ∧ i<m
instance (m i:Nat) : Decidable (partialIn m i) := by unfold partialIn;infer_instance
instance (m i:Nat) : Decidable (partialOut m i) := by unfold partialOut;infer_instance

theorem partial_attachments (m i:Nat) (hm:4≤m) :
    (fActive m (m-1) i ↔ partialIn m i) ∧
    (bActive m 0 i ↔ partialOut m i ∨ i=0 ∨ i=stop m) := by
  unfold fActive bActive partialIn partialOut;omega

def lowerReverse (m a:Nat) :=
  4+(railCorners (period m) true outward a (a+1) inward (fun i=>decide (fActive m (m-2) i))).length+
    (railCorners (period m) true inward a (a+1) outward (fun i=>decide (partialOut m i))).length

def upEnd (m a:Nat) := if a+1<m then a+1 else stop m

def upperReverse (m a:Nat) :=
  let b:=upEnd m a
  (2+(if a=0 then 0 else 1)+(if b=stop m then 0 else 1))+
    (railCorners (period m) true outward a b inward (fun i=>decide (partialIn m i))).length+
    (railCorners (period m) false inward a b outward (fun i=>decide (bActive m 1 i))).length

theorem lower_reverse_length {m a:Nat} (hm:4≤m) (ha:a+1<m) :
    lowerReverse m a=if a=0 then 5 else 6 := by
  let b:=a+1
  have ne:a≠b:=by dsimp [b];omega
  let low:=if a=0 then [0] else [b]
  let up:=pick (a≠0) a
  have lo:=rail_count (period m) true outward a b inward (fun i=>decide (fActive m (m-2) i)) low
    (by unfold low;split <;> simp) (fun i=>by
      simp only [decide_eq_true_eq,(corner_types ne i).1]
      by_cases z:a=0 <;> simp [low,b,z,fActive,edgeA,between,period] <;> omega)
  have hi:=rail_count (period m) true inward a b outward (fun i=>decide (partialOut m i)) up
    (by unfold up pick;split <;> simp) (fun i=>by
      simp only [decide_eq_true_eq,(corner_types ne i).2.1]
      by_cases z:a=0 <;> simp [up,b,z,partialOut,edgeB,between,period] <;> omega)
  unfold lowerReverse
  rw [lo,hi]
  by_cases z:a=0 <;> simp [low,up,z]

theorem upper_reverse_length {m a:Nat} (hm:4≤m) (ha:a<m) :
    upperReverse m a=if a=0 then 7 else if a+1=m then 5 else 6 := by
  let b:=upEnd m a
  have sp:=stop_range hm
  have ne:a≠b:=by unfold b upEnd;split <;> omega
  let low:=if a+1<m then pick (a=0) 0 ++ [a+1] else []
  let up:=if a+1<m then pick (a=0) 0 ++ [a+1] else [m,stop m]
  have tr (i:Nat): (i<period m ∧ partialIn m i ∧ edgeA a b i ↔ i∈low) ∧
      (i<period m ∧ bActive m 1 i ∧ edgeA a b i ↔ i∈up) := by
    have bd:m+1<period m:=by unfold period;omega
    by_cases z:a=0 <;> by_cases cont:a+1<m <;>
      simp (disch:=omega) [low,up,b,upEnd,cont,z,partialIn,bActive,edgeA,between,pick,if_pos,if_neg] <;> (repeat' split) <;> omega
  have lo:=rail_count (period m) true outward a b inward (fun i=>decide (partialIn m i)) low
    (by by_cases z:a=0 <;> by_cases cont:a+1<m <;> simp (disch:=omega) [low,pick,z,cont,if_pos,if_neg]) (fun i=>by
      simp only [decide_eq_true_eq,(corner_types ne i).1];exact (tr i).1)
  have hi:=rail_count (period m) false inward a b outward (fun i=>decide (bActive m 1 i)) up
    (by by_cases z:a=0 <;> by_cases cont:a+1<m <;> simp (disch:=omega) [up,pick,z,cont,if_pos,if_neg] <;> omega) (fun i=>by
      simp only [decide_eq_true_eq,(corner_types ne i).2.2.2];exact (tr i).2)
  change (2+_+_)+(railCorners (period m) true outward a b inward _).length+(railCorners (period m) false inward a b outward _).length=_
  rw [lo,hi]
  by_cases z:a=0 <;> by_cases cont:a+1<m <;> simp (disch:=omega) [low,up,b,upEnd,cont,z,pick,if_pos,if_neg] <;> omega

/-- Layer 0 is the final forward sweep, 1 the partial path, and 2 the
first backward sweep. Read around the missing return arc of the partial
path, retaining its two bivalent ends before measuring length. -/
def bridgeWalk (m:Nat) : List (Nat×Nat×Leg) :=
  [(0,m-1,outward),(0,0,outward),(1,0,inward),(1,0,outward),
   (2,0,inward),(2,stop m,inward),(1,stop m,outward),
   (1,m-1,outward),(1,m-1,inward)]
def ordinaryCorner (m:Nat) (node:Nat×Nat×Leg) :=
  !(node.1==1 && node.2.2==outward && (node.2.1==0 || node.2.1==stop m))

def mixedReverse (m:Nat) :=
  (bridgeWalk m).countP (ordinaryCorner m)+
    (railCorners (period m) true outward (m-1) 0 inward (fun i=>decide (fActive m (m-2) i))).length+
    (railCorners (period m) false inward (stop m) 0 outward (fun i=>decide (bActive m 1 i))).length+
    (railCorners (period m) true inward (m-1) (stop m) inward (fun i=>decide (partialIn m i))).length

/-- Nothing is silently skipped on the long two wrapping arcs or after
the final occupied station of the partial path. -/
theorem mixed_reverse_length {m:Nat} (hm:4≤m) : mixedReverse m=7 := by
  have sp:=stop_range hm
  have a:m-1≠0:=by omega
  have p:stop m≠0:=by omega
  have w:m-1≠stop m:=by omega
  have l:=rail_count (period m) true outward (m-1) 0 inward (fun i=>decide (fActive m (m-2) i)) [] (by simp) (fun i=>by
    simp only [decide_eq_true_eq,(corner_types a i).1]
    simp [fActive,edgeA,between];omega)
  have u:=rail_count (period m) false inward (stop m) 0 outward (fun i=>decide (bActive m 1 i)) [] (by simp) (fun i=>by
    simp only [decide_eq_true_eq,(corner_types p i).2.2.2]
    simp [bActive,edgeA,between];omega)
  have t:=rail_count (period m) true inward (m-1) (stop m) inward (fun i=>decide (partialIn m i)) [] (by simp) (fun i=>by
    have e : railBetween true inward (m-1) (stop m) inward i ↔ between (m-1) (stop m) i := by
      unfold railBetween between
      by_cases z:i=0 <;> simp [key,z,a,p] <;> (repeat' split) <;> omega
    simp only [decide_eq_true_eq,e]
    simp [between,partialIn,show m-1<stop m by omega];omega)
  unfold mixedReverse
  rw [l,u,t]
  simp [bridgeWalk,ordinaryCorner,List.countP_cons,show (m-1==0)=false from beq_eq_false_iff_ne.mpr a,
    show (m-1==stop m)=false from beq_eq_false_iff_ne.mpr w]

end MuThree.Annular.Faces
