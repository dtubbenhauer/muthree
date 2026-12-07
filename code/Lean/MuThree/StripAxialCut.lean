import MuThree.StripAxialDarts

/-! The closed reflection double as a ribbon graph on physical coordinate
rays. Its edge reversal exchanges the two endpoints of an ordinary ray
or the two sheets of an exterior leg. The turn uses the cyclic angular
order at the physical vertex, reversed on the reflected sheet. -/
set_option Elab.async false
namespace MuThree.StripAxial
open MuThree.Double.Diagram MuThree.RibbonSlicing
open MuThree.StripSix (graph ports panel panels tailPanels)

def frameAt (ms:List Bool) (i:Nat) := frame (chartAt ms i)
def label (ms:List Bool) (i j:Nat) := shift i ((frameAt ms i).name j)
def slab (ms:List Bool) (i:Nat) : Slab Address :=
  let f:=frameAt ms i
  ⟨f.west,f.east,f.graph,label ms i⟩
def slabs (ms:List Bool) := (List.range (ms.length+1)).map (slab ms)

@[ext] structure Dart (ms:List Bool) where
  place : Nat
  index : Nat
  present : place≤ms.length
  body : (frameAt ms place).bound≤index
  valid : index<(frameAt ms place).graph.size

def address {ms:List Bool} (d:Dart ms) := label ms d.place d.index

theorem local_data (ms:List Bool) (i:Nat) (j:Fin (frameAt ms i).graph.size) :
    Incidence (chartAt ms i) (frameAt ms i) j := (frame_facts _).2.1 j

private theorem left_bound (ms:List Bool) (i:Nat) (hi:i≤ms.length) :
    (frameAt ms i).west=(if 0<i then 6 else 0) := by
  change (if (chartAt ms i).west.isSome then 6 else 0)=_
  rw [(slot_status ms i hi).1];simp
private theorem right_bound (ms:List Bool) (i:Nat) (hi:i≤ms.length) :
    (frameAt ms i).east=(if i<ms.length then 6 else 0) := by
  change (if (chartAt ms i).east.isSome then 6 else 0)=_
  rw [(slot_status ms i hi).2];simp

private theorem before {ms:List Bool} (d e:Dart ms) (precedes:d.place<e.place) :
    (address d).origin.1 < (address e).origin.1 := by
  have dh:=(local_data ms d.place ⟨d.index,d.valid⟩).2.2.2.2 d.body
  have eh:=(local_data ms e.place ⟨e.index,e.valid⟩).2.2.2.2 e.body
  have vd := (cut_limits ms d.place d.present _).mp dh.1
  have ve := (cut_limits ms e.place e.present _).mp eh.1
  dsimp only at vd ve
  have de:=d.present;have ee:=e.present
  change ((frameAt ms d.place).name d.index).origin.1+18*(d.place:Int)<
    ((frameAt ms e.place).name e.index).origin.1+18*(e.place:Int)
  omega

theorem address_injective {ms:List Bool} {d e:Dart ms} (eq:address d=address e) : d=e := by
  have nodes : d.place=e.place := by
    by_cases h:d.place<e.place
    · have lt:=before d e h;rw [eq] at lt;omega
    by_cases k:e.place<d.place
    · have lt:=before e d k;rw [eq] at lt;omega
    omega
  obtain ⟨a,u,ha,bu,vu⟩:=d;obtain ⟨b,v,hb,bv,vv⟩:=e
  change a=b at nodes;subst b
  have small:=shift_inj (a:Int) eq
  have nums: (⟨u,vu⟩:Fin (frameAt ms a).graph.size)=⟨v,vv⟩:=(frame_facts _).2.2 _ _ bu bv small
  exact Dart.ext rfl (congrArg Fin.val nums)

theorem neighbors_at (ms:List Bool) (i:Nat) (hi:i<ms.length) (j:Fin 6) :
    label ms i ((frameAt ms i).west+j)=label ms (i+1) j := by
  let b:=ms[i]
  have first :(chartAt ms i).east=some b := List.getElem?_eq_getElem hi
  have second:(chartAt ms (i+1)).west=some b := by simp [chartAt,b,List.getElem?_eq_getElem hi]
  let c:=chartAt ms i;let v:=chartAt ms (i+1)
  have hc:c=⟨c.west,some b⟩:=by change chartAt ms i=_;cases h:chartAt ms i with | mk w e=>simp_all [c]
  have hv:v=⟨some b,v.east⟩:=by change chartAt ms (i+1)=_;cases h:chartAt ms (i+1) with | mk w e=>simp_all [v]
  have seam:(frame c).name ((frame c).west+j)=shift 1 ((frame v).name j):=by
    calc
      _ = (frame ⟨c.west,some b⟩).name ((frame ⟨c.west,some b⟩).west+j) := by rw [←hc]
      _ = shift 1 ((frame ⟨some b,v.east⟩).name j) := seam_names c.west v.east b j
      _ = _ := by rw [←hv]
  change shift i ((frame c).name ((frame c).west+j))=shift (i+1:Nat) ((frame v).name j)
  rw [seam,shift_shift];rfl

theorem other_lt (ms:List Bool) (i:Nat) {j:Nat} (h:j<(frameAt ms i).graph.size) :
    (frameAt ms i).other j<(frameAt ms i).graph.size := (local_data ms i ⟨j,h⟩).1
private theorem other_invol (ms:List Bool) (i:Nat) {j:Nat} (h:j<(frameAt ms i).graph.size) :
    (frameAt ms i).other ((frameAt ms i).other j)=j := (local_data ms i ⟨j,h⟩).2.1
private theorem bound_fits (ms:List Bool) (i:Nat) : (frameAt ms i).bound≤(frameAt ms i).graph.size :=
  (frame_facts _).1
private theorem port_inside (ms:List Bool) (i:Nat) {j:Nat} (port:j<(frameAt ms i).bound) :
    (frameAt ms i).bound≤(frameAt ms i).other j :=
  (local_data ms i ⟨j,Nat.lt_of_lt_of_le port (bound_fits ms i)⟩).2.2.1 port

private theorem same_end (ms:List Bool) (i:Nat) {j:Nat} (h:j<(frameAt ms i).graph.size)
    (west:j<(frameAt ms i).west ∨ (frameAt ms i).other j<(frameAt ms i).west) :
    label ms i j=label ms i ((frameAt ms i).other j) := by
  have q:=(local_data ms i ⟨j,h⟩).2.2.2.1
  have q':(frameAt ms i).name j=(frameAt ms i).name ((frameAt ms i).other j):=by simpa only [Fin.val_mk,if_pos west] using q
  exact congrArg (shift i) q'
private theorem across_end (ms:List Bool) (i:Nat) {j:Nat} (h:j<(frameAt ms i).graph.size)
    (west:¬(j<(frameAt ms i).west ∨ (frameAt ms i).other j<(frameAt ms i).west)) :
    opposite (label ms i j)=label ms i ((frameAt ms i).other j) := by
  have q:=(local_data ms i ⟨j,h⟩).2.2.2.1
  have q':opposite ((frameAt ms i).name j)=(frameAt ms i).name ((frameAt ms i).other j):=by simpa only [Fin.val_mk,if_neg west] using q
  exact (opposite_shift _ _).trans (congrArg (shift i) q')

/-- Every physical endpoint has its counterpart in the same slab or the
adjacent slab, including the leftmost and rightmost flowers. -/
theorem has_opposite (ms:List Bool) (d:Dart ms) : ∃a:Dart ms,address a=opposite (address d) := by
  obtain ⟨i,u,hi,bu,vu⟩:=d
  let f:=frameAt ms i
  let j:=f.other u
  have win:f.west≤u:=by change f.west+f.east≤u at bu;omega
  have vj:j<f.graph.size:=other_lt ms i vu
  by_cases body:f.bound≤j
  · refine ⟨⟨i,j,hi,body,vj⟩,(across_end ms i vu ?_).symm⟩
    change ¬(u<f.west ∨ j<f.west);change f.west+f.east≤j at body;omega
  by_cases west:j<f.west
  · have ip:0<i:=by have w:=left_bound ms i hi;change f.west=_ at w;split at w <;> omega
    obtain ⟨l,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
    have left:l<ms.length:=by omega
    have six:f.west=6:=(left_bound ms (l+1) hi).trans (if_pos ip)
    let g:=frameAt ms l
    have outgoing:g.east=6:=(right_bound ms l (by omega)).trans (if_pos left)
    let p:=g.west+j
    have port:p<g.bound:=by change g.west+j<g.west+g.east;omega
    have pv:p<g.graph.size:=Nat.lt_of_lt_of_le port (bound_fits _ _)
    have inner:=port_inside ms l port
    have outside:¬(p<g.west ∨ g.other p<g.west):=by change g.west+g.east≤g.other p at inner;have ge:g.west≤p:=Nat.le_add_right _ _;omega
    have across:=across_end ms l pv outside
    have near:=neighbors_at ms l left ⟨j,by omega⟩
    have thisEnd:=same_end ms (l+1) vu (Or.inr west)
    exact ⟨⟨l,g.other p,by omega,inner,other_lt ms l pv⟩,across.symm.trans (congrArg opposite (near.trans thisEnd.symm))⟩
  · have eq:f.west+(j-f.west)=j:=by omega
    let p:=j-f.west
    have fp:p<f.east:=by change ¬f.west+f.east≤j at body;dsimp [p];omega
    have next:i<ms.length:=by have e:=right_bound ms i hi;change f.east=_ at e;split at e <;> omega
    have six:f.east=6:=(right_bound ms i hi).trans (if_pos next)
    let g:=frameAt ms (i+1)
    have westSix:g.west=6:=(left_bound ms (i+1) (by omega)).trans (if_pos (by omega))
    have pw:p<g.west:=by omega
    have port:p<g.bound:=by change p<g.west+g.east;omega
    have pv:p<g.graph.size:=Nat.lt_of_lt_of_le port (bound_fits _ _)
    have link:=neighbors_at ms i next ⟨p,by omega⟩
    change label ms i (f.west+p)=label ms (i+1) p at link
    rw [eq] at link
    have there:=same_end ms (i+1) pv (Or.inl pw)
    have here:=across_end ms i vu (by change ¬(u<f.west ∨ j<f.west);omega)
    exact ⟨⟨i+1,g.other p,by omega,port_inside ms _ port,other_lt ms _ pv⟩,(here.trans (link.trans there)).symm⟩

noncomputable def partner {ms:List Bool} (d:Dart ms) : Dart ms := (has_opposite ms d).choose
theorem physical_partner {ms:List Bool} (d:Dart ms) : address (partner d)=opposite (address d) :=
  (has_opposite ms d).choose_spec
theorem partner_involution {ms:List Bool} (d:Dart ms) : partner (partner d)=d := by
  apply address_injective;rw [physical_partner,physical_partner,opposite_invol]

def turn {ms:List Bool} (d:Dart ms) : Dart ms :=
  let info:=(local_data ms d.place ⟨d.index,d.valid⟩).2.2.2.2 d.body
  ⟨d.place,rot (frameAt ms d.place).bound d.index,d.present,info.2.1,info.2.2⟩


private theorem positioned {ms:List Bool} {pre post:List (Slab Address)} {s:Slab Address}
    (eq:slabs ms=pre++s::post) : pre.length≤ms.length ∧ slab ms pre.length=s := by
  have count:=congrArg List.length eq
  simp [slabs] at count
  have enough:pre.length<ms.length+1:=by omega
  have atSlot:=congrArg (fun (ss:List (Slab Address))=>ss[pre.length]?) eq
  simp only [slabs,List.getElem?_map,List.getElem?_range enough,Option.map_some,
    List.getElem?_append_right (Nat.le_refl pre.length),Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at atSlot
  exact ⟨by omega,atSlot⟩

private theorem slab_occurs (ms:List Bool) (i:Nat) (h:i≤ms.length) : slab ms i∈slabs ms :=
  List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩

private theorem seam_between (ms:List Bool) (i:Nat) (hi:i<ms.length) :
    seam (slab ms i) (slab ms (i+1)) := by
  have left: (frameAt ms i).east=6 := (right_bound ms i (by omega)).trans (if_pos hi)
  have right: (frameAt ms (i+1)).west=6 := (left_bound ms (i+1) (by omega)).trans (if_pos (by omega))
  exact ⟨left.trans right.symm,fun j hj=>neighbors_at ms i hi ⟨j,by change j<(frameAt ms i).east at hj;omega⟩⟩

private theorem ends (ms:List Bool) (i k:Nat) (eq:i+k=ms.length) :
    suffixSeams (slab ms i) ((List.range' (i+1) k).map (slab ms)) := by
  induction k generalizing i with
  | zero=>
    change (frameAt ms i).east=0
    exact (right_bound ms i (by omega)).trans (if_neg (by omega))
  | succ k ih=>
    change seam (slab ms i) (slab ms (i+1)) ∧ suffixSeams (slab ms (i+1)) ((List.range' ((i+1)+1) k).map (slab ms))
    exact ⟨seam_between ms i (by omega),ih (i+1) (by omega)⟩

private theorem every_seam (ms:List Bool) : ClosedSeams (slabs ms) := by
  rw [slabs,List.range_eq_range']
  change (frameAt ms 0).west=0 ∧ suffixSeams (slab ms 0) ((List.range' 1 ms.length).map (slab ms))
  exact ⟨(left_bound ms 0 (by omega)).trans (if_neg (by omega)),ends ms 0 ms.length (by omega)⟩

private theorem local_slab (ms:List Bool) (i:Nat) (hi:i≤ms.length) :
    Local (slab ms i) (fun a b=>∃d:Dart ms,address d=a ∧ address (partner d)=b) where
  bounds := bound_fits ms i
  mate_lt j := other_lt ms i j.isLt
  invol j := other_invol ms i j.isLt
  west j w := by
    let f:=frameAt ms i
    have p:j<f.bound:=by change j<f.west at w;change j<f.west+f.east;omega
    have near:=port_inside ms i p
    change f.west+f.east≤f.other j at near
    change f.west≤f.other j;omega
  east j w := by
    let f:=frameAt ms i
    have p:f.west+j<f.bound:=by change j<f.east at w;change f.west+j<f.west+f.east;omega
    exact Or.inr (port_inside ms i p)
  bond j := by
    let f:=frameAt ms i
    let q:=f.other j
    change if j.val<f.west ∨ q<f.west then label ms i j=label ms i q else ∃d:Dart ms,address d=label ms i j ∧ address (partner d)=label ms i q
    split
    next h=>exact same_end ms i j.isLt h
    next h=>
      have eq:=across_end ms i j.isLt h
      by_cases bu:f.bound≤j.val
      · exact ⟨⟨i,j,hi,bu,j.isLt⟩,rfl,(physical_partner _).trans eq⟩
      · let d:Dart ms:=⟨i,q,hi,port_inside ms i (by omega : j.val<f.bound),other_lt ms i j.isLt⟩
        have rev:opposite (address d)=label ms i j:=(congrArg opposite eq).symm.trans (opposite_invol _)
        refine ⟨partner d,(physical_partner d).trans rev,?_⟩
        rw [partner_involution];rfl

/-- Exact cut of the global physical reflection double, for any finite
marking and every dart of the two sheets. -/
theorem physical_cut (ms:List Bool) : Cut (@partner ms) (@turn ms) address (slabs ms) where
  injective := address_injective
  interior d := by
    obtain ⟨p,q,h⟩:=List.mem_iff_append.mp (slab_occurs ms d.place d.present)
    exact ⟨p,slab ms d.place,q,d.index,h,d.body,d.valid,rfl⟩
  unique pre s post i pre' t post' j h h' bi vi bj vj same := by
    obtain ⟨hs,rfl⟩:=positioned h
    obtain ⟨ht,rfl⟩:=positioned h'
    let x:Dart ms:=⟨pre.length,i,hs,bi,vi⟩
    let y:Dart ms:=⟨pre'.length,j,ht,bj,vj⟩
    have eq:x=y:=address_injective same
    exact ⟨congrArg Dart.place eq,congrArg Dart.index eq⟩
  onto s hs j b v := by
    obtain ⟨i,pi,rfl⟩:=List.mem_map.mp hs
    have ok:=List.mem_range.mp pi
    exact ⟨⟨i,j,by omega,b,v⟩,rfl⟩
  localLaw s hs := by
    obtain ⟨i,pi,rfl⟩:=List.mem_map.mp hs
    exact local_slab ms i (Nat.le_of_lt_succ (List.mem_range.mp pi))
  rotation s hs j b v d eq := by
    obtain ⟨i,pi,rfl⟩:=List.mem_map.mp hs
    let y:Dart ms:=⟨i,j,Nat.le_of_lt_succ (List.mem_range.mp pi),b,v⟩
    have id:d=y:=address_injective eq
    rw [id];rfl
  seams := every_seam ms

private theorem tail_size (b:Bool) (ms:List Bool) : (tailPanels b ms).length=ms.length+1 := by
  induction ms generalizing b with
  | nil=>rfl
  | cons a ms ih=>simp [tailPanels,ih]

private theorem panel_count (ms:List Bool) : (panels ms).length=ms.length+1 := by
  cases ms with
  | nil=>rfl
  | cons b ms=>simp [panels,tail_size]

private theorem tail_get (b:Bool) (ms:List Bool) (i:Nat) (hi:i≤ms.length) :
    (tailPanels b ms)[i]?=some (panel ⟨(b::ms)[i]?,ms[i]?⟩) := by
  induction i generalizing b ms with
  | zero=>cases ms <;> rfl
  | succ i ih=>
    cases ms with
    | nil=>simp at hi
    | cons a ms=>exact ih a ms (by simpa using hi)

private theorem panel_get (ms:List Bool) (i:Nat) (hi:i≤ms.length) :
    (panels ms)[i]?=some (panel (chartAt ms i)) := by
  cases ms with
  | nil=>
    have z:i=0:=by simpa using hi
    subst i;rfl
  | cons b ms=>
    cases i with
    | zero=>rfl
    | succ i=>
      have h:=tail_get b ms i (by simpa using hi)
      simpa only [panels,List.getElem?_cons_succ,chartAt,Nat.succ_ne_zero,if_false,Nat.succ_sub_one] using h

theorem exact_panels (ms:List Bool) :
    (slabs ms).map (fun s=>(s.east,s.graph))=panels ms := by
  apply List.ext_getElem?
  intro i
  by_cases hi:i≤ms.length
  · rw [panel_get ms i hi]
    simp only [slabs,List.getElem?_map,List.getElem?_range (by omega : i<ms.length+1),Option.map_some];rfl
  · have sz:(slabs ms).length=ms.length+1:=by simp [slabs]
    rw [List.getElem?_eq_none (by simp only [List.length_map,sz];omega),List.getElem?_eq_none (by rw [panel_count];omega)]

/-- The Laurent coefficient function of the closed global axial graph in
any A₂ spider interpretation is the computed six-state contraction. -/
theorem physical_bracket (F:MuThree.StripSix.PlanarRules) (ms:List Bool) :
    F.closed (@partner ms) (@turn ms)=MuThree.StripSix.sourceBracket ms := by
  rw [F.cut (physical_cut ms),exact_panels,MuThree.StripSix.sewn_bracket]

theorem ordinary_chain_double (F:MuThree.StripSix.PlanarRules) (ms:List Bool) :
    F.closed (@partner ms) (@turn ms) (MuThree.StripSix.headDegree ms)=2 ∧
    ∀d,MuThree.StripSix.headDegree ms<d → F.closed (@partner ms) (@turn ms) d=0 := by
  rw [physical_bracket];exact MuThree.StripSix.axial_chain_double ms

theorem all_top_second (F:MuThree.StripSix.PlanarRules) (k:Nat) :
    let ms:=List.replicate (k+1) true
    F.closed (@partner ms) (@turn ms) (MuThree.StripSix.headDegree ms-2)=169*3^k+19*((k:Int)+2)+2 := by
  dsimp only;rw [physical_bracket];exact MuThree.StripSix.axial_second k

theorem single_second (F:MuThree.StripSix.PlanarRules) : F.closed (@partner []) (@turn []) 10=80 := by
  rw [physical_bracket];exact MuThree.StripSix.axial_second_single

end MuThree.StripAxial
