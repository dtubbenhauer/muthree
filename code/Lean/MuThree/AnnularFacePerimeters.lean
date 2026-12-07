import MuThree.AnnularFaceCover

/-! Measure each closed first-return orbit by its actual trivalent
vertices. Both types of radial attachment are scanned along every rail
segment. Bivalent endpoints of the partial path contribute zero. -/
set_option Elab.async false
namespace MuThree.Annular.Faces
open Leg

instance (r:RowKind) (e:Bool) (p q x:Node) : Decidable (crosses r e p q x) := by
  unfold crosses;infer_instance

def innerPoints (m:Nat) (r:RowKind) (p q:Node) (s:Leg) :=
  ((List.range (period m)).filter fun i=>genuine m r i s && decide (crosses r (startsEast r p) p q (i,s))).length
def vertex (m:Nat) (r:RowKind) (p:Node) := if genuine m r p.1 p.2 then 1 else 0
def arcDegree (m:Nat) (r:RowKind) (p q:Node) :=
  vertex m r p+vertex m r q+innerPoints m r p q inward+innerPoints m r p q outward
def termDegree (m:Nat) (x y:Wire) := arcDegree m (receive m x).1 (receive m x).2 (depart m y).2
def measure (m:Nat) (f:Sector) :=
  match orbit m f with
  | []=>0
  | w::ws=>(((w::ws).zip (ws++[w])).map (fun (a,b)=>termDegree m a b)).sum

private theorem none_before {m r a b s} (next:Transit m r a b)
    (h:∀i,genuine m r i s=true → blocker m r (startsEast r a) (i,s)=true) :
    innerPoints m r a b s=0 := by
  apply List.length_eq_zero_iff.mpr;apply List.filter_eq_nil_iff.mpr
  intro i hi present
  simp only [Bool.and_eq_true,decide_eq_true_eq] at present
  have bad:=next.no_earlier (i,s) present.2
  rw [h i present.1] at bad;contradiction

private theorem genuine_active {m r i s} (h:genuine m r i s=true) : activeAt m r s i=true := by
  simp only [genuine,Bool.and_eq_true] at h;exact h.1

theorem measured_up {m r a b} (next:Transit m r (a,inward) (b,inward)) :
    arcDegree m r (a,inward) (b,inward)=2+
      (railCorners (period m) (goForward r) inward a b outward (fun i=>genuine m r i outward)).length := by
  have start:=next.start
  have finish:=next.finish
  change activeAt m r inward a=true at start
  have end':activeAt m r inward b=true:=by simpa [blocker,startsEast] using finish
  have zero:=none_before (s:=inward) next (fun i h=>by simp [blocker,startsEast,genuine_active h])
  unfold arcDegree;rw [zero]
  simp only [vertex,genuine,start,end']
  change _=_;simp only [show (inward==outward)=false by decide,Bool.and_false,Bool.not_false,Bool.and_true,if_true,Nat.add_zero]
  rfl

theorem measured_down {m r a b} (next:Transit m r (b,outward) (a,outward))
    (west:startsEast r (b,outward)=false) :
    arcDegree m r (b,outward) (a,outward)=vertex m r (b,outward)+vertex m r (a,outward)+
      (railCorners (period m) (goForward r) outward a b inward (fun i=>genuine m r i inward)).length := by
  have zero:=none_before (s:=outward) next (fun i h=>by simp [blocker,west,genuine_active h])
  unfold arcDegree;rw [zero,Nat.add_zero]
  simp only [innerPoints,crosses,west,Bool.false_eq_true,if_false,railCorners,railBetween,fromKey]

private theorem full_vertex {m r a} (h:r≠.partialPath) (on:activeAt m r a.2 a.1=true) : vertex m r a=1 := by
  have hr:(r==.partialPath)=false:=beq_eq_false_iff_ne.mpr h
  simp [vertex,genuine,hr,on]

private theorem partial_in (m:Nat) : (fun i=>genuine m .partialPath i inward)=(fun i=>decide (partialIn m i)) := by funext i;simp [genuine,activeAt,partialIn]
private theorem partial_out (m:Nat) (hm:4≤m) : (fun i=>genuine m .partialPath i outward)=(fun i=>decide (partialOut m i)) := by
  funext i;have sp:=stop_range hm
  by_cases a:i=0 <;> by_cases b:i=stop m <;>
    simp [genuine,activeAt,partialOut,a,b] <;> omega

@[simp] private theorem f_ne (t:Nat) : (RowKind.forward t==RowKind.partialPath)=false:=rfl
@[simp] private theorem b_ne (t:Nat) : (RowKind.backward t==RowKind.partialPath)=false:=rfl

theorem forward_measure {m t a:Nat} (ht:t+3≤m) (ha:fActive m (t+1) a) :
    measure m (.forward t a)=fLength m t a := by
  let b:=fNext m t a
  have ⟨u,d⟩:=forward_turns ht ha
  have lo:=measured_down d.2 (by rfl)
  have up:=measured_up u.2
  have hb:=(f_adjacent ht ha).2.1
  change arcDegree m (.forward (t+1)) (a,inward) (b,inward)+(arcDegree m (.forward t) (b,outward) (a,outward)+0)=_
  simp [receive,lowerRow,upperRow] at up lo
  rw [up,lo]
  simp [vertex,genuine,activeAt,ha,hb,b,fLength,goForward,Nat.add_assoc] <;> omega

theorem backward_measure {m t a:Nat} (hm:4≤m) (ht:t+3≤m) (ha:bActive m (t+1) a) :
    measure m (.backward t a)=bLength m t a := by
  let b:=bNext m t a
  have ⟨u,d⟩:=backward_turns hm ht ha
  have lo:=measured_down d.2 (by rfl)
  have up:=measured_up u.2
  have hb:=(b_adjacent hm ht ha).2.1
  change arcDegree m (.backward (t+1)) (a,inward) (b,inward)+(arcDegree m (.backward t) (b,outward) (a,outward)+0)=_
  simp [receive,lowerRow,upperRow] at up lo
  rw [up,lo]
  simp [vertex,genuine,activeAt,ha,hb,b,bLength,goForward,Nat.add_assoc] <;> omega

theorem lower_measure {m a:Nat} (hm:4≤m) (ha:a+1<m) :
    measure m (.lower a)=lowerReverse m a := by
  have ⟨u,d⟩:=lower_turns hm ha
  have lo:=measured_down d.2 (by rfl)
  have up:=measured_up u.2
  have into:fActive m (m-2+1) a:=by unfold fActive;omega
  have out:fActive m (m-2+1) (a+1):=by unfold fActive;omega
  change arcDegree m .partialPath (a,inward) (a+1,inward)+(arcDegree m (.forward (m-2)) (a+1,outward) (a,outward)+0)=_
  simp [receive,lowerRow,upperRow] at up lo
  rw [up,lo,partial_out _ hm]
  simp [receive,upperRow,lowerRow,vertex,genuine,activeAt,into,out,goForward,lowerReverse] <;> omega

theorem upper_measure {m a:Nat} (hm:4≤m) (ha:a<m) :
    measure m (.upper a)=upperReverse m a := by
  have ⟨u,d⟩:=upper_turns hm ha
  have sp:=stop_range hm
  have high:a<upEnd m a:=by unfold upEnd;split <;> omega
  have nz:upEnd m a≠0:=by omega
  have belongs:upEnd m a<m ∨ upEnd m a=stop m:=by unfold upEnd;split <;> omega
  have lo:=measured_down d.2 (by simp [receive,lowerRow,startsEast,nz])
  have up:=measured_up u.2
  change arcDegree m (.backward 0) (a,inward) (upEnd m a,inward)+(arcDegree m .partialPath (upEnd m a,outward) (a,outward)+0)=_
  simp [receive,lowerRow,upperRow] at up lo
  rw [up,lo,partial_in]
  have sa:a≠stop m:=by omega
  simp [receive,upperRow,lowerRow,vertex,genuine,activeAt,ha,belongs,nz,sa,goForward,upperReverse,
    show a<m ∨ a=stop m from Or.inl ha] <;> omega

/-- The two partial-rail segments on the mixed walk have lengths two
and one. The second is only the short edge leaving the bivalent start. -/
private theorem mixed_partial (m:Nat) (hm:4≤m) :
    arcDegree m .partialPath (m-1,inward) (stop m,outward)=2 ∧
    arcDegree m .partialPath (0,outward) (0,inward)=1 := by
  have sp:=stop_range hm
  have p:stop m≠0:=by omega
  have z:m-1≠0:=by omega
  have n:m-1≠stop m:=by omega
  have list (s:Leg) : ((List.range (period m)).filter (fun i=>genuine m .partialPath i s &&
      decide (crosses .partialPath true (m-1,inward) (stop m,outward) (i,s)))).length=(if s=outward then 1 else 0) := by
    let hits:List Nat:=if s=outward then [m-1] else []
    have nd:hits.Nodup:=by cases s <;> simp [hits]
    let actual:List Nat:=((List.range (period m)).filter (fun i=>genuine m .partialPath i s &&
      decide (crosses .partialPath true (m-1,inward) (stop m,outward) (i,s))))
    have eq (i:Nat):i∈actual ↔ i∈hits:=by
      cases s <;> by_cases a:i=0 <;> by_cases b:i=stop m <;>
        simp (disch:=omega) [actual,hits,genuine,activeAt,crosses,fromKey,goForward,key,between,z,p,n,a,b,
          if_pos,if_neg] <;> omega
    have hi:actual.Nodup:=List.Pairwise.filter _ List.nodup_range
    have per:actual.Perm hits:=List.perm_iff_count.mpr (fun i=>by rw [hi.count,nd.count];simp only [eq])
    exact per.length_eq.trans (by cases s <;> rfl)
  have short (s:Leg) : innerPoints m .partialPath (0,outward) (0,inward) s=0:=by
    apply List.length_eq_zero_iff.mpr;apply List.filter_eq_nil_iff.mpr;intro i _ ok
    cases s <;> by_cases a:i=0 <;> simp [startsEast,crosses,fromKey,goForward,key,between,a] at ok <;> omega
  constructor
  · have one:innerPoints m .partialPath (m-1,inward) (stop m,outward) outward=1:=list outward
    have zero:innerPoints m .partialPath (m-1,inward) (stop m,outward) inward=0:=list inward
    unfold arcDegree;rw [one,zero]
    simp [vertex,genuine,activeAt,p,n,z,show m-1<m by omega]
  · simp [arcDegree,short,vertex,genuine,activeAt,show 0<m by omega]

theorem mixed_measure {m:Nat} (hm:4≤m) : measure m .mixed=mixedReverse m := by
  have ⟨_,u,_,d⟩:=mixed_turns hm
  have lo:=measured_down d.2 (by rfl);have up:=measured_up u.2
  have ⟨e,f⟩:=mixed_partial m hm
  change arcDegree m .partialPath (m-1,inward) (stop m,outward)+(arcDegree m (.backward 0) (stop m,inward) (0,inward)+
      (arcDegree m .partialPath (0,outward) (0,inward)+(arcDegree m (.forward (m-2)) (0,outward) (m-1,outward)+0)))=_
  simp [receive,lowerRow,upperRow] at up lo
  rw [e,f,up,lo,mixed_reverse_length hm]
  have sp:=stop_range hm
  have a:m-1≠0:=by omega
  have p:stop m≠0:=by omega
  have l:=rail_count (period m) true outward (m-1) 0 inward (fun i=>decide (fActive m (m-2) i)) [] (by simp) (fun i=>by
    simp only [decide_eq_true_eq,(corner_types a i).1]
    simp [fActive,edgeA,between];omega)
  have r:=rail_count (period m) false inward (stop m) 0 outward (fun i=>decide (bActive m 1 i)) [] (by simp) (fun i=>by
    simp only [decide_eq_true_eq,(corner_types p i).2.2.2]
    simp [bActive,edgeA,between];omega)
  have s:fActive m (m-2+1) (m-1):=by unfold fActive;omega
  have zero:fActive m (m-2+1) 0:=Or.inl rfl
  simp [receive,upperRow,lowerRow,vertex,genuine,activeAt,s,zero,goForward,l,r]

end MuThree.Annular.Faces
