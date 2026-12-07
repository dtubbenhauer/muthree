import Applications.OrdinaryCutWindow
import Mathlib.Data.List.Chain

/-! Computable clockwise boundary walks in the nine physically marked axial panels.
The two banks of each panel are joined through the actual geometric edge across
the two outermost ports. -/
namespace MuThree.Application.OrdinaryBoundary
open OrdinaryMixed OrdinaryConsecutive OrdinaryCutWindow OrdinaryDualRoutes
open StripAxial (Chart Frame chartAt)
open Double.Diagram (rot)

inductive Out where
 | leg (j:Nat)
 | port (j:Nat)
 deriving DecidableEq, Repr

def scan (f:Frame) : Nat→Nat→Option Out
 | 0,_=>none
 | k+1,i=>let j:=rot f.bound i
           if (f.name j).free then some (.leg j)
           else if f.other j<f.bound then some (.port (f.other j))
           else scan f k (f.other j)

def bank (c:Chart) (north:Bool) : List Nat :=
 match c.west,c.east,north with
 | none,none,true=>[1,8,26,38,59,66]
 | none,none,false=>[69,63,45,34,13,4]
 | none,some _,true=>[4,11,29,41]
 | none,some _,false=>[48,37,16,7]
 | some false,none,true=>[5,8,20,32,53]
 | some false,none,false=>[60,63,57,39,28]
 | some true,none,true=>[20,32,53,60,63]
 | some true,none,false=>[57,39,28,7,4]
 | some false,some _,true=>[8,11,23,35]
 | some false,some _,false=>[42,31]
 | some true,some _,true=>[23,35]
 | some true,some _,false=>[42,31,10,7]

def low (c:Chart) (b:Bool) := (bank c b).headD 0
def high (c:Chart) (b:Bool) := (bank c b).getLastD 0

def chain (p:ℕ→ℕ→Bool) : List ℕ→Bool
 | a::b::xs=>p a b && chain p (b::xs)
 | _=>true

def here (c:Chart) (a b:Nat) := scan (frame c) 30 a==some (.leg b)

def properties (c:Chart) := let f:=frame c;let both:=bank c true++bank c false
 both.Nodup ∧ (∀j:Fin f.graph.size,f.bound≤j.val → (j.val∈both ↔ (f.name j).free=true)) ∧
 (∀j∈both,f.bound≤j ∧ j<f.graph.size ∧ (f.name j).free=true) ∧
 (∀b:Bool,bank c b≠[] ∧ chain (here c) (bank c b)=true) ∧
 (c.west=none → here c (high c false) (low c true)=true) ∧
 (c.east=none → here c (high c true) (low c false)=true)

instance (c:Chart) : Decidable (properties c) := by unfold properties;dsimp only;infer_instance

def joins (w e:Option Bool) (m:Bool) := let c:Chart:=⟨w,some m⟩;let d:Chart:=⟨some m,e⟩
  let f:=frame c;let g:=frame d
  scan f 30 (high c true)=some (.port f.west) ∧ scan g 30 (g.other 0)=some (.leg (low d true)) ∧
  scan g 30 (high d false)=some (.port 2) ∧ scan f 30 (f.other (f.west+2))=some (.leg (low c false))
instance (w e:Option Bool) (m:Bool) : Decidable (joins w e m) := by unfold joins;infer_instance

set_option maxRecDepth 100000 in
private theorem checked : StripSix.options.all (fun w=>StripSix.options.all (fun e=>
    decide (properties ⟨w,e⟩) && [false,true].all (fun m=>decide (joins w e m))))=true := by native_decide

theorem chart (c:Chart) : properties c := by
  obtain ⟨w,e⟩:=c
  have z:=List.all_eq_true.mp (List.all_eq_true.mp checked w (StripSix.all_options w)) e (StripSix.all_options e)
  rw [Bool.and_eq_true] at z
  exact of_decide_eq_true z.1

theorem joining (w e:Option Bool) (m:Bool) : joins w e m := by
  have z:=List.all_eq_true.mp (List.all_eq_true.mp checked w (StripSix.all_options w)) e (StripSix.all_options e)
  rw [Bool.and_eq_true] at z
  exact of_decide_eq_true (List.all_eq_true.mp z.2 m (by cases m <;> simp))

variable {ms:List Bool}

/-- A successful port read keeps the actual outgoing dart; the continuation
begins at the physical partner on the other side of its seam. -/
def Meaning (d:Dart ms) : Option Out→Prop
 | none=>True
 | some (.leg j)=>∃b:Dart ms,b.place=d.place ∧ b.index=j ∧ Read d b
 | some (.port j)=>∃b:Dart ms,b.place=d.place ∧ (frameAt ms d.place).other b.index=j ∧
       ∀t:Dart ms,Read (partner b) t → Read d t

theorem sound (d:Dart ms) (k:ℕ) : Meaning d (scan (frameAt ms d.place) k d.index) := by
  induction k generalizing d with
  | zero=>trivial
  | succ k ih=>
    let f:=frameAt ms d.place
    let j:=rot f.bound d.index
    change Meaning d (if (f.name j).free then _ else if f.other j<f.bound then _ else _)
    by_cases gray:(f.name j).free=true
    · rw [if_pos gray];exact ⟨turn d,rfl,rfl,.done _ gray⟩
    rw [if_neg gray]
    have no:Free (turn d)=false := by change (f.name j).free=false;simpa using gray
    by_cases port:f.other j<f.bound
    · rw [if_pos port];exact ⟨turn d,rfl,rfl,fun _ h=>.pass d no h⟩
    rw [if_neg port]
    let e:Dart ms:=⟨d.place,f.other j,d.present,(Nat.le_of_not_gt port),other_lt ms d.place (turn d).valid⟩
    have edge:partner (turn d)=e:=in_slab _ (Nat.le_of_not_gt port)
    have next:=ih e
    change Meaning e (scan f k (f.other j)) at next
    cases h:scan f k (f.other j) with
    | none=>trivial
    | some exit=>
      rw [h] at next
      cases exit with
      | leg a=>obtain ⟨b,bp,bi,r⟩:=next;exact ⟨b,bp,bi,.pass _ no (edge ▸ r)⟩
      | port p=>obtain ⟨b,bp,bi,r⟩:=next;exact ⟨b,bp,bi,fun t ht=>.pass _ no (edge ▸ r t ht)⟩

theorem within {d e:Dart ms} (hp:d.place=e.place) (hit:scan (frameAt ms d.place) 30 d.index=some (.leg e.index)) :
    Read d e := by
  have v:=sound d 30;rw [hit] at v
  obtain ⟨b,bp,bi,r⟩:=v
  exact (Dart.ext (bp.trans hp) bi) ▸ r

private theorem portSize (ms:List Bool) (i q:ℕ) (h:q<(frameAt ms i).bound) :
    q<(frameAt ms i).graph.size := Nat.lt_of_lt_of_le h (actual _).2.2.2.1

def enter (ms:List Bool) (i q:ℕ) (hi:i≤ms.length) (port:q<(frameAt ms i).bound) : Dart ms :=
  let v:=portSize ms i q port
  ⟨i,(frameAt ms i).other q,hi,(local_data ms i ⟨q,v⟩).2.2.1 port,other_lt ms i v⟩

theorem widths (ms:List Bool) (i:ℕ) (h:i<ms.length) :
    (frameAt ms i).east=3 ∧ (frameAt ms (i+1)).west=3 := by
  obtain ⟨_,right⟩:=StripAxial.slot_status ms i (by omega)
  obtain ⟨left,_⟩:=StripAxial.slot_status ms (i+1) (by omega)
  simp only [frameAt,(actual _).2.1,(actual _).2.2.1,halfPorts,right,left]
  simp_all

theorem seam_edge (ms:List Bool) (i:ℕ) (hi:i<ms.length) (p:Fin 3) :
    let f:=frameAt ms i;let g:=frameAt ms (i+1)
    let a:=enter ms i (f.west+p.val) (by omega) (by change f.west+p.val<f.west+f.east;apply Nat.add_lt_add_left;exact ((widths ms i hi).1.symm ▸ p.isLt))
    let b:=enter ms (i+1) p.val (by omega) (by change _<_+_;rw [(widths ms i hi).2];omega)
    partner a=b := by
  let f:=frameAt ms i;let g:=frameAt ms (i+1)
  have pw:f.west+p.val < f.bound:=by change _<f.west+f.east;have:= (widths ms i hi).1;change f.east=3 at this;omega
  have pe:p.val<g.bound:=by change _<g.west+g.east;have:=(widths ms i hi).2;change g.west=3 at this;omega
  let a:=enter ms i (f.west+p.val) (by omega) pw
  let b:=enter ms (i+1) p.val (by omega) pe
  have h:=neighbors_at ms i hi p
  have west:p.val<g.west:=by have:=(widths ms i hi).2;change g.west=3 at this;omega
  have right := (local_data ms (i+1) ⟨p.val,portSize _ _ _ pe⟩).2.2.2.1
  have left := (local_data ms i ⟨f.west+p.val,portSize _ _ _ pw⟩).2.2.2.1
  have ab:f.bound≤f.other (f.west+p.val):=a.body
  have no:¬(f.west+p.val<f.west ∨ f.other (f.west+p.val)<f.west):=by change f.west+f.east≤_ at ab;omega
  change (if f.west+p.val<f.west ∨ f.other (f.west+p.val)<f.west then _ else across (f.name (f.west+p.val))=f.name a.index) at left
  have l:across (f.name (f.west+p.val))=f.name a.index:=by simpa only [if_neg no] using left
  change (if p.val<g.west ∨ g.other p.val<g.west then g.name p=g.name b.index else _) at right
  have r:g.name p=g.name b.index:=by simpa only [if_pos (Or.inl west)] using right
  apply address_injective;rw [physical_partner]
  change across (StripAxial.shift i (f.name a.index))=StripAxial.shift (i+1:Nat) (g.name b.index)
  rw [←l,←r,across_shift,across_twice];exact h


theorem after_port (d:Dart ms) (q:ℕ) (port:q<(frameAt ms d.place).bound)
    (exit:scan (frameAt ms d.place) 30 d.index=some (.port q)) (e:Dart ms) :
    Read (partner (enter ms d.place q d.present port)) e → Read d e := by
  have v:=sound d 30;rw [exit] at v
  obtain ⟨b,bp,bi,path⟩:=v
  have eq:b=enter ms d.place q d.present port:=by
    apply Dart.ext
    · exact bp
    have sz:b.index<(frameAt ms d.place).graph.size:=by rw [←bp];exact b.valid
    have inv:=(local_data ms d.place ⟨b.index,sz⟩).2.1
    change b.index=(frameAt ms d.place).other q
    rw [←bi];exact inv.symm
  rw [eq] at path;exact path e

def follows (ms:List Bool) (x y:ℕ×ℕ) : Prop := ∀ d e:Dart ms,
    d.place=x.1 → d.index=x.2 → e.place=y.1 → e.index=y.2 → Read d e

theorem self_step (ms:List Bool) (i j k:ℕ) (hit:here (chartAt ms i) j k=true) :
    follows ms (i,j) (i,k) := by
  intro d e a b c g
  apply within (a.trans c.symm)
  simpa only [a,b,g,frameAt] using (beq_iff_eq.mp hit)

set_option maxHeartbeats 900000 in
theorem outer_steps (ms:List Bool) (i:ℕ) (hi:i<ms.length) :
    let c:=chartAt ms i;let d:=chartAt ms (i+1)
    follows ms (i,high c true) (i+1,low d true) ∧
    follows ms (i+1,high d false) (i,low c false) := by
  let c:=chartAt ms i;let d:=chartAt ms (i+1)
  have a:c.east=some ms[i]:=List.getElem?_eq_getElem hi
  have b:d.west=some ms[i]:=by simp [d,chartAt,List.getElem?_eq_getElem hi]
  have w:c=⟨c.west,some ms[i]⟩:=by rw [←a]
  have e:d=⟨some ms[i],d.east⟩:=by rw [←b]
  have t:=joining c.west d.east ms[i]
  unfold joins at t;rw [←w,←e] at t
  obtain ⟨outN,inN,outS,inS⟩:=t
  have widths:=widths ms i hi
  let f:=frameAt ms i;let g:=frameAt ms (i+1)
  have east:f.east=3:=widths.1;have west:g.west=3:=widths.2
  have x₀:f.west+0<f.bound:=by change _<f.west+f.east;omega
  have x₂:f.west+2<f.bound:=by change _<f.west+f.east;omega
  have y₀:0<g.bound:=by change 0<g.west+g.east;omega
  have y₂:2<g.bound:=by change 2<g.west+g.east;omega
  constructor
  · rintro ⟨u,j,hu,bj,vj⟩ ⟨v,k,hv,bk,vk⟩ up idx vp idk
    change u=i at up;change v=i+1 at vp;subst u;subst v
    change j=high c true at idx;change k=low d true at idk
    have out:scan f 30 j=some (.port (f.west+0)):=by simpa only [idx,Nat.add_zero] using outN
    have seam:partner (enter ms i (f.west+0) hu x₀)=enter ms (i+1) 0 hv y₀:=seam_edge ms i hi 0
    apply after_port (⟨i,j,hu,bj,vj⟩:Dart ms) (f.west+0) x₀ out ⟨i+1,k,hv,bk,vk⟩
    rw [seam]
    apply within (d:=enter ms (i+1) 0 hv y₀) (e:=⟨i+1,k,hv,bk,vk⟩) rfl
    exact idk.symm ▸ inN
  · rintro ⟨u,j,hu,bj,vj⟩ ⟨v,k,hv,bk,vk⟩ up idx vp idk
    change u=i+1 at up;change v=i at vp;subst u;subst v
    change j=high d false at idx;change k=low c false at idk
    have out:scan g 30 j=some (.port 2):=by simpa only [idx] using outS
    have seam:partner (enter ms i (f.west+2) hv x₂)=enter ms (i+1) 2 hu y₂:=seam_edge ms i hi 2
    apply after_port (⟨i+1,j,hu,bj,vj⟩:Dart ms) 2 y₂ out ⟨i,k,hv,bk,vk⟩
    rw [←seam,partner_involution]
    apply within (d:=enter ms i (f.west+2) hv x₂) (e:=⟨i,k,hv,bk,vk⟩) rfl
    exact idk.symm ▸ inS

end MuThree.Application.OrdinaryBoundary
