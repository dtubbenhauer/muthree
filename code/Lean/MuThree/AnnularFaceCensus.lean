import MuThree.AnnularFaceReversal

/-! Count the geometric face walks of Appendix B for all m≥4. The two
boundary circles are marked faces and contribute no interior degree.
Only trivalent rail attachments count in the lengths. -/
set_option Elab.async false
namespace MuThree.Annular.Faces

def forwardBand (m t:Nat) := (fStops m (t+1)).map (fLength m t)
def backwardBand (m t:Nat) := (bStops m (t+1)).map (bLength m t)
def reverseBand (m:Nat) := (List.range (m-1)).map (lowerReverse m) ++ [mixedReverse m] ++
    (List.range m).map (upperReverse m)
def layers (band:Nat→List Nat) : Nat→List Nat
  | 0=>[]
  | k+1=>layers band k++band k

def interiorLengths (m:Nat) :=
  layers (forwardBand m) (m-2) ++ reverseBand m ++ layers (backwardBand m) (m-2)

private theorem count_one (L:List Nat) (nd:L.Nodup) (f:Nat→Nat) (n a:Nat) (event:Prop) [Decidable event]
    (occurs:a∈L) (char:∀x∈L,f x=n ↔ event ∧ x=a) :
    (L.map f).count n=if event then 1 else 0 := by
  rw [List.count_eq_countP,List.countP_map]
  by_cases yes:event
  · have same: (List.map f L).count n=L.count a:=by
      rw [List.count_eq_countP,List.countP_map,List.count_eq_countP]
      apply List.countP_congr;intro x hx;simp [Function.comp_def,char x hx,yes]
    simpa [List.count_eq_countP,List.countP_map,yes] using same.trans (nd.count.trans (if_pos occurs))
  · rw [if_neg yes,List.countP_eq_zero];intro x hx
    simp [Function.comp_def,char x hx,yes]

private theorem is_degree (xs:List Nat) (only:∀i∈xs,i=5 ∨ i=6 ∨ i=7) :
    xs.count 5+xs.count 6+xs.count 7=xs.length := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    have tail:=ih (fun i hit=>only i (by simp [hit]))
    have h:=only x (by simp)
    rcases h with rfl|rfl|rfl <;> simp [List.count_cons] <;> omega

private theorem allF (m t:Nat) (ht:t+3≤m) : forwardBand m t=List.replicate (t+2) 6 := by
  have h: (fStops m (t+1)).map (fLength m t)=(fStops m (t+1)).map (Function.const _ 6):=
    List.map_congr_left (fun a ha=>forward_hexagon ht ((f_stops _ _ _ (by omega)).mp ha))
  change (fStops m (t+1)).map _=List.replicate _ _
  rw [h,List.map_const]
  simp [fStops]

private theorem stop_distinct (m t:Nat) : (bStops m t).Nodup := by
  unfold bStops
  split
  next h=>
    apply List.nodup_append.mpr
    refine ⟨List.nodup_range,by simp,?_⟩
    intro a ha b hb;simp at ha hb;omega
  next=>simp [List.nodup_range]

private theorem singleB (m t:Nat) (hm:4≤m) (ht:t+3≤m) :
    let b:=backwardBand m t
    b.count 5=(if m+t+1=stop m then 1 else 0) ∧ b.count 7=(if m+t=stop m then 1 else 0) ∧
    b.length+b.count 7=m+t+2 ∧ ∀i∈b,i=5 ∨ i=6 ∨ i=7 := by
  let us:=bStops m (t+1)
  have top:m+t∈us:=(b_stops _ _ _).mpr (Or.inl (by omega))
  have pause:stop m∈us:=(b_stops _ _ _).mpr (Or.inr rfl)
  have each (a:Nat) (ha:a∈us) := backward_degrees hm ht ((b_stops _ _ _).mp ha)
  have five := count_one us (stop_distinct ..) (bLength m t) 5 (m+t) (m+t+1=stop m) top
    (fun a ha=>by rw [each a ha];(repeat' split) <;> omega)
  have seven := count_one us (stop_distinct ..) (bLength m t) 7 (stop m) (m+t=stop m) pause
    (fun a ha=>by rw [each a ha];(repeat' split) <;> omega)
  refine ⟨five,seven,?_,?_⟩
  · dsimp only
    change (us.map _).length+(us.map _).count 7=_
    rw [seven,List.length_map]
    have hi:m+t≤stop m:=by unfold stop;omega
    unfold us bStops
    (repeat' split) <;> simp <;> omega
  · intro i h; obtain ⟨a,ha,rfl⟩:=List.mem_map.mp h
    rw [each a ha];(repeat' split) <;> omega

private theorem reverse_stats (m:Nat) (hm:4≤m) :
    (reverseBand m).length=2*m ∧ (reverseBand m).count 5=2 ∧ (reverseBand m).count 7=2 ∧
    ∀i∈reverseBand m,i=5 ∨ i=6 ∨ i=7 := by
  have lo (a:Nat) (ha:a∈List.range (m-1)) := lower_reverse_length hm (by have h:=List.mem_range.mp ha;omega : a+1<m)
  have hi (a:Nat) (ha:a∈List.range m) := upper_reverse_length hm (List.mem_range.mp ha)
  have l5:=count_one (List.range (m-1)) List.nodup_range (lowerReverse m) 5 0 True
    (List.mem_range.mpr (by omega)) (fun a h=>by rw [lo a h];split <;> simp_all)
  have l7: ((List.range (m-1)).map (lowerReverse m)).count 7=0:=by
    apply List.count_eq_zero.mpr;intro hit;obtain ⟨a,h,e⟩:=List.mem_map.mp hit
    rw [lo a h] at e;split at e <;> omega
  have h5:=count_one (List.range m) List.nodup_range (upperReverse m) 5 (m-1) True
    (List.mem_range.mpr (by omega)) (fun a h=>by rw [hi a h];(repeat' split) <;> simp <;> omega)
  have h7:=count_one (List.range m) List.nodup_range (upperReverse m) 7 0 True
    (List.mem_range.mpr (by omega)) (fun a h=>by rw [hi a h];(repeat' split) <;> simp <;> omega)
  simp only [if_true] at l5 h5 h7
  constructor
  · simp [reverseBand];omega
  refine ⟨?_,?_,?_⟩
  · simp [reverseBand,List.count_append,l5,h5,mixed_reverse_length hm]
  · simp [reverseBand,List.count_append,l7,h7,mixed_reverse_length hm]
  · intro i h;simp only [reverseBand,List.mem_append,List.mem_singleton,List.mem_map] at h
    rcases h with (⟨a,ha,rfl⟩|rfl)|⟨a,ha,rfl⟩
    · rw [lo a ha];split <;> omega
    · rw [mixed_reverse_length hm];omega
    · rw [hi a ha];(repeat' split) <;> omega

private theorem f_stats (m k:Nat) (hk:k+2≤m) :
    let fs:=layers (forwardBand m) k
    2*fs.length=k*(k+3) ∧ fs.count 5=0 ∧ fs.count 7=0 ∧ ∀a∈fs,a=6 := by
  induction k with
  | zero=>simp [layers]
  | succ k ih=>
    have ⟨n,p,h,all⟩:=ih (by omega)
    simp only [layers,allF m k (by omega),List.length_append,List.length_replicate,List.count_append,List.count_replicate,List.mem_append,List.mem_replicate]
    refine ⟨?_,by simpa using p,by simpa using h,?_⟩
    · simp [Nat.mul_add,Nat.add_mul] at n ⊢;omega
    · intro a ha;rcases ha with z|z;exact all a z;exact z.2

private theorem b_stats (m k:Nat) (hm:4≤m) (hk:k+2≤m) :
    let bs:=layers (backwardBand m) k
    2*(bs.length+bs.count 7)=k*(2*m+k+3) ∧
    bs.count 5=(if stop m-m-1<k then 1 else 0) ∧
    bs.count 7=(if stop m-m<k then 1 else 0) ∧ ∀a∈bs,a=5 ∨ a=6 ∨ a=7 := by
  have p:=stop_range hm
  induction k with
  | zero=>simp [layers]
  | succ k ih=>
    obtain ⟨n,f,h,all⟩:=ih (by omega)
    obtain ⟨fB,hB,nB,aB⟩:=singleB m k hm (by omega)
    simp only [layers,List.length_append,List.count_append,List.mem_append]
    constructor
    · simp [Nat.mul_add,Nat.add_mul] at n ⊢;omega
    refine ⟨?_,?_,?_⟩
    · rw [f,fB];(repeat' split) <;> omega
    · rw [h,hB];(repeat' split) <;> omega
    · intro a ha;rcases ha with ht|ht;exact all a ht;exact aB a ht

theorem annular_face_census (m:Nat) (hm:4≤m) :
    let fs:=interiorLengths m
    fs.count 5=3 ∧ fs.count 6=2*m*m-m-7-2*(m%2) ∧ fs.count 7=2+m%2 ∧
    ∀a∈fs,a=5 ∨ a=6 ∨ a=7 := by
  obtain ⟨nF,pF,hF,aF⟩:=f_stats m (m-2) (by omega)
  obtain ⟨nB,pB,hB,aB⟩:=b_stats m (m-2) hm (by omega)
  obtain ⟨nR,pR,hR,aR⟩:=reverse_stats m hm
  let fs:=interiorLengths m
  have all:∀a∈fs,a=5 ∨ a=6 ∨ a=7:=by
    intro a ha;simp only [fs,interiorLengths,List.mem_append] at ha
    rcases ha with (f|r)|b;exact Or.inr (Or.inl (aF a f));exact aR a r;exact aB a b
  have pen:stop m-m-1<m-2:=by unfold stop;omega
  have sep:(if stop m-m<m-2 then 1 else 0)=m%2:=by unfold stop;split <;> omega
  rw [if_pos pen] at pB;rw [sep] at hB
  have five:fs.count 5=3:=by simp [fs,interiorLengths,List.count_append,pF,pR,pB]
  have seven:fs.count 7=2+m%2:=by simp [fs,interiorLengths,List.count_append,hF,hR,hB]
  refine ⟨five,?_,seven,all⟩
  have bySize:=is_degree fs all
  rw [five,seven] at bySize
  change _=(layers (forwardBand m) (m-2)++ reverseBand m++layers (backwardBand m) (m-2)).length at bySize
  simp only [List.length_append,nR] at bySize
  rw [hB] at nB
  obtain ⟨q,eq⟩:=Nat.exists_eq_add_of_le hm
  have F:(m-2)*(m-2+3)=(q+2)*(q+5):=by rw [eq];congr 1 <;> omega
  have B:(m-2)*(2*m+(m-2)+3)=(q+2)*(3*q+13):=by rw [eq];congr 1 <;> omega
  rw [F] at nF;rw [B] at nB
  have square:2*m*m=2*q*q+16*q+32:=by rw [eq];simp [Nat.mul_add,Nat.add_mul];omega
  rw [square]
  simp [Nat.mul_add,Nat.add_mul] at nF nB
  rw [Nat.mul_left_comm q 3 q] at nB
  rw [Nat.mul_assoc 2 q q]
  change fs.count 6=_
  omega

end MuThree.Annular.Faces
