import MuThree.AnnularFaceGeometry

/-! Exact boundary walks in ordinary forward and backward bands. Each
walk has four bridge corners plus the genuine trivalent attachment
points strictly between them on its two rails. The latter are counted
directly by scanning the actual occupied stations in their cyclic order. -/
set_option Elab.async false
namespace MuThree.Annular.Faces
open Leg

def railCorners (L:Nat) (fw:Bool) (s:Leg) (a b:Nat) (other:Leg) (present:Nat→Bool) :=
  (List.range L).filter (fun x=>present x && decide (railBetween fw s a b other x))

private theorem key_bounds (fw:Bool) (s:Leg) (x:Nat) : 2*x≤key fw x s ∧ key fw x s≤2*x+1 := by
  cases fw <;> cases s <;> by_cases z:x=0 <;> simp [key,z]

private theorem arc_order {fw:Bool} {s r:Leg} {a b:Nat} (ne:a≠b) (i:Nat) :
    railBetween fw s a b r i ↔ between a b i ∨
      i=a ∧ key fw a s<key fw i r ∨ i=b ∧ key fw i r<key fw b s := by
  have left:=key_bounds fw s a;have right:=key_bounds fw s b;have x:=key_bounds fw r i
  unfold railBetween between
  (repeat' split) <;> omega

def edgeA (a b i:Nat) := between a b i ∨ i=a ∧ a=0 ∨ i=b ∧ b≠0
def edgeB (a b i:Nat) := between a b i ∨ i=a ∧ a≠0 ∨ i=b ∧ b=0
instance (a b i:Nat) : Decidable (edgeA a b i) := by unfold edgeA;infer_instance
instance (a b i:Nat) : Decidable (edgeB a b i) := by unfold edgeB;infer_instance

theorem corner_types {a b:Nat} (ne:a≠b) (i:Nat) :
    (railBetween true outward a b inward i ↔ edgeA a b i) ∧
    (railBetween true inward a b outward i ↔ edgeB a b i) ∧
    (railBetween false outward a b inward i ↔ edgeB a b i) ∧
    (railBetween false inward a b outward i ↔ edgeA a b i) := by
  simp only [arc_order ne,edgeA,edgeB]
  by_cases x:i=a <;> by_cases y:i=b <;> by_cases u:a=0 <;> by_cases v:b=0 <;>
    simp_all [key] <;> omega

/-- An exhaustive list of distances along a rail can be short even when
a long run of stations was empty. This lemma converts exhaustive,
nonrepeating physical stations to their exact number of corners. -/
theorem rail_count (L:Nat) (fw:Bool) (s:Leg) (a b:Nat) (r:Leg) (present:Nat→Bool)
    (vertices:List Nat) (nd:vertices.Nodup)
    (trace:∀i, i<L ∧ present i=true ∧ railBetween fw s a b r i ↔ i∈vertices) :
    (railCorners L fw s a b r present).length=vertices.length := by
  have left:(railCorners L fw s a b r present).Nodup:=List.Pairwise.filter _ List.nodup_range
  apply List.Perm.length_eq;apply List.perm_iff_count.mpr;intro i
  have same:i∈railCorners L fw s a b r present ↔ i∈vertices:=by
    simpa only [railCorners,List.mem_filter,List.mem_range,Bool.and_eq_true,decide_eq_true_eq] using trace i
  rw [left.count,nd.count];simp only [same]

def fLow (m t a b:Nat) : List Nat := if a=0 then [0] else if b=0 then [] else [b]
def fHigh (m t a b:Nat) : List Nat := if a=0 then [m-(t+2)] else if b=0 then [a,0] else [a]

def fLength (m t a:Nat) :=
  let b:=fNext m t a
  4+(railCorners (period m) true outward a b inward (fun i=>decide (fActive m t i))).length+
    (railCorners (period m) true inward a b outward (fun i=>decide (fActive m (t+2) i))).length

private theorem fLists {m t a:Nat} (ht:t+3≤m) (active:fActive m (t+1) a) (i:Nat) :
    let b:=fNext m t a
    (i<period m ∧ fActive m t i ∧ edgeA a b i ↔ i∈fLow m t a b) ∧
    (i<period m ∧ fActive m (t+2) i ∧ edgeB a b i ↔ i∈fHigh m t a b) := by
  unfold fNext fActive period edgeA edgeB fLow fHigh between at *
  by_cases z:a=0 <;> by_cases n:a+1<m <;>
    simp [z,n] <;> (repeat' split) <;> omega

theorem forward_hexagon {m t a:Nat} (ht:t+3≤m) (active:fActive m (t+1) a) :
    fLength m t a=6 := by
  let b:=fNext m t a
  have ne:a≠b:=Ne.symm (f_adjacent ht active).1
  have low : (fLow m t a b).Nodup:=by unfold fLow;(repeat' split) <;> simp
  have high : (fHigh m t a b).Nodup:=by unfold fHigh;(repeat' split) <;> simp_all
  have lo:=rail_count (period m) true outward a b inward (fun i=>decide (fActive m t i)) (fLow m t a b) low (fun i=>by
    simp only [decide_eq_true_eq,(corner_types ne i).1]; exact (fLists ht active i).1)
  have up:=rail_count (period m) true inward a b outward (fun i=>decide (fActive m (t+2) i)) (fHigh m t a b) high (fun i=>by
    simp only [decide_eq_true_eq,(corner_types ne i).2.1];exact (fLists ht active i).2)
  change 4+_+_=6
  rw [lo,up]
  unfold fLow fHigh
  (repeat' split) <;> simp_all

def pick (yes:Prop) [Decidable yes] (x:Nat) : List Nat := if yes then [x] else []
@[simp] theorem mem_pick {p:Prop} [Decidable p] {x i:Nat} : i∈pick p x ↔ p ∧ i=x := by
  by_cases h:p <;> simp [pick,h]
@[simp] theorem length_pick {p:Prop} [Decidable p] {x:Nat} : (pick p x).length=(if p then 1 else 0) := by
  by_cases h:p <;> simp [pick,h]

def bLow (m t a b:Nat) := pick (a≠0 ∧ bActive m t a) a ++ pick (b=0) 0
def newInGap (m t a b:Nat) := m+t+1≠stop m ∧ between a b (m+t+1)
instance (m t a b:Nat) : Decidable (newInGap m t a b) := by unfold newInGap;infer_instance
def bHigh (m t a b:Nat) := pick (a=0) 0 ++ pick (b≠0) b ++ pick (newInGap m t a b) (m+t+1)

def bLength (m t a:Nat) :=
  let b:=bNext m t a
  4+(railCorners (period m) false outward a b inward (fun i=>decide (bActive m t i))).length+
    (railCorners (period m) false inward a b outward (fun i=>decide (bActive m (t+2) i))).length

private theorem bLists {m t a:Nat} (hm:4≤m) (ht:t+3≤m) (active:bActive m (t+1) a) (i:Nat) :
    let b:=bNext m t a
    (i<period m ∧ bActive m t i ∧ edgeB a b i ↔ i∈bLow m t a b) ∧
    (i<period m ∧ bActive m (t+2) i ∧ edgeA a b i ↔ i∈bHigh m t a b) := by
  have no:=(b_adjacent hm ht active).2.2 i
  have ns:=(b_adjacent hm ht active).2.1
  have ne:=(b_adjacent hm ht active).1
  dsimp only at *
  simp only [bLow,bHigh,List.mem_append,mem_pick]
  unfold edgeA edgeB newInGap at *
  unfold bActive period stop at *
  by_cases x: a<bNext m t a <;> simp [between,x] at * <;> omega

private theorem bSizes {m t a:Nat} (hm:4≤m) (ht:t+3≤m) (active:bActive m (t+1) a) :
    let b:=bNext m t a
    4+(bLow m t a b).length+(bHigh m t a b).length=
        if a=m+t ∧ m+t+1=stop m then 5 else if a=stop m ∧ m+t=stop m then 7 else 6 := by
  have hmp : m+t≤stop m := by unfold stop;omega
  have last : a≤m+t ∨ a=stop m := by unfold bActive at active;omega
  have ord:a=0 ∨ 0<a ∧ a<m+t ∨ a=m+t ∨ m+t<a ∧ a=stop m := by omega
  have special:m+t+1<stop m ∨ m+t+1=stop m ∨ m+t=stop m := by omega
  rcases ord with h|⟨h,k⟩|h|⟨h,k⟩ <;> rcases special with x|x|x <;>
    simp (disch:=omega) [bLow,bHigh,bNext,bActive,newInGap,between,List.length_append,length_pick,if_pos,if_neg] <;> omega

theorem backward_degrees {m t a:Nat} (hm:4≤m) (ht:t+3≤m) (active:bActive m (t+1) a) :
    bLength m t a=if a=m+t ∧ m+t+1=stop m then 5 else if a=stop m ∧ m+t=stop m then 7 else 6 := by
  let b:=bNext m t a
  have ne:a≠b:=Ne.symm (b_adjacent hm ht active).1
  have ilo:m+t+1≠0:=by omega
  have notB:b≠m+t+1 ∨ ¬newInGap m t a b := by
    unfold newInGap between
    by_cases c:a<b <;> simp [c] <;> omega
  have low:(bLow m t a b).Nodup:=by
    unfold bLow pick;(repeat' split) <;> simp_all
  have high:(bHigh m t a b).Nodup:=by
    unfold bHigh pick;(repeat' split) <;> simp_all
  have l:=rail_count (period m) false outward a b inward (fun i=>decide (bActive m t i)) (bLow m t a b) low (fun i=>by
    simp only [decide_eq_true_eq,(corner_types ne i).2.2.1];exact (bLists hm ht active i).1)
  have u:=rail_count (period m) false inward a b outward (fun i=>decide (bActive m (t+2) i)) (bHigh m t a b) high (fun i=>by
    simp only [decide_eq_true_eq,(corner_types ne i).2.2.2];exact (bLists hm ht active i).2)
  change 4+(railCorners (period m) false outward a b inward _).length+(railCorners (period m) false inward a b outward _).length=_
  rw [l,u];exact bSizes hm ht active

end MuThree.Annular.Faces
