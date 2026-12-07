import MuThree.OrdinaryForkSites
import MuThree.OrdinaryMixedClosure

/-! Actual negative-leg flags: the global generating set is the union of
the unique marked/free material flags of one sign in each axial slab.
Both choices of the global orientation give the same count. The two ends
of every physical gray edge occur in the same slab with opposite signs.
-/
namespace MuThree.OrdinaryNegativeLegs
open StripAxial (Chart Frame chartAt)
open OrdinaryMixed OrdinaryForkSites

def signAt (c:Chart) (p:StripAxial.P) := sign ((StripAxial.splits (StripAxial.tiles c) (StripAxial.marks c)).getD []) p

def selected (c:Chart) (invert:Bool) (j:Nat) :=
  let f:=frame c;let a:=f.name j
  decide (f.bound≤j ∧ j<f.graph.size) && a.free && (signAt c a.origin == invert)

def pool (c:Chart) (invert:Bool) := (List.range (frame c).graph.size).filter (selected c invert)

def count (c:Chart) : Nat := match c.west,c.east with
  | none,none=>6 | none,some _=>4 | some _,none=>5 | some _,some _=>3

def paired (c:Chart) := let f:=frame c;∀j:Fin f.graph.size, f.bound≤j.val → (f.name j).free=true →
  let k:=f.other j;f.bound≤k ∧ k<f.graph.size ∧ (f.name k).free=true ∧ (f.name k).origin=(f.name j).target ∧
  (signAt c (f.name j).origin != signAt c (f.name k).origin)=true
instance (c:Chart) : Decidable (paired c) := by unfold paired;infer_instance

set_option maxRecDepth 50000 in
private theorem finite : StripSix.options.all (fun w=>StripSix.options.all (fun e=>
    let c:Chart:=⟨w,e⟩;decide (paired c) && [false,true].all (fun b=>(pool c b).length==count c)))=true := by native_decide

theorem slots (c:Chart) (b:Bool) : (pool c b).length=count c := by
  have h:=List.all_eq_true.mp (List.all_eq_true.mp finite c.west (StripSix.all_options _)) c.east (StripSix.all_options _)
  rw [Bool.and_eq_true] at h
  exact beq_iff_eq.mp (List.all_eq_true.mp h.2 b (by cases b <;> simp))

theorem paired_here (c:Chart) : paired c := by
  have h:=List.all_eq_true.mp (List.all_eq_true.mp finite c.west (StripSix.all_options _)) c.east (StripSix.all_options _)
  rw [Bool.and_eq_true] at h;exact of_decide_eq_true h.1

def negative {ms:List Bool} (rev:Bool) (d:Dart ms) := selected (chartAt ms d.place) rev d.index
def Site (ms:List Bool) (rev:Bool) := {d:Dart ms // negative rev d=true}

theorem selected_iff (ms:List Bool) (rev:Bool) (d:Dart ms) :
    negative rev d=true ↔ ((frameAt ms d.place).name d.index).free=true ∧
    signAt (chartAt ms d.place) ((frameAt ms d.place).name d.index).origin=rev := by
  simp only [negative,selected,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  exact ⟨fun h=>⟨h.1.2,h.2⟩,fun h=>⟨⟨⟨d.body,d.valid⟩,h.1⟩,h.2⟩⟩

/-- The global partner of any free dart is its actual other gray leg.
Thus each material matching arc contains exactly one chosen site. -/
theorem one_end {ms:List Bool} (d:Dart ms) (gray:((frameAt ms d.place).name d.index).free=true) :
    (partner d).place=d.place ∧ ∀rev,negative rev (partner d)=!(negative rev d) := by
  let c:=chartAt ms d.place;let f:=frame c
  let k:=f.other d.index
  obtain ⟨bound,valid,free,edge,signs⟩:=paired_here c ⟨d.index,d.valid⟩ d.body gray
  let other:Dart ms:=⟨d.place,k,d.present,bound,valid⟩
  have q:partner d=other:=by
    apply address_injective
    rw [physical_partner]
    have raw: across (f.name d.index)=f.name k:=by
      have both:¬(d.index<f.west ∨ k<f.west):=by
        have db:=d.body;change f.west+f.east≤d.index at db;change f.west+f.east≤k at bound;omega
      have loc:=(local_data ms d.place ⟨d.index,d.valid⟩).2.2.2.1
      change (if d.index<f.west ∨ k<f.west then f.name d.index=f.name k else across (f.name d.index)=f.name k) at loc
      simpa only [if_neg both] using loc
    exact (across_shift _ _).trans (congrArg (StripAxial.shift d.place) raw)
  rw [q];refine ⟨rfl,fun rev=>?_⟩
  have first:=selected_iff ms rev d
  have second:=selected_iff ms rev other
  change _ ↔ (f.name k).free=true ∧ signAt c (f.name k).origin=rev at second
  change _ ↔ (f.name d.index).free=true ∧ signAt c (f.name d.index).origin=rev at first
  change (f.name d.index).free=true at gray
  change (f.name k).free=true at free
  change (signAt c (f.name d.index).origin != signAt c (f.name k).origin)=true at signs
  simp only [gray,free,true_and] at first second
  cases aa:signAt c (f.name d.index).origin <;> cases ab:signAt c (f.name k).origin <;> cases rev <;>
    simp_all

def inventory (ms:List Bool) (rev:Bool) := (List.range (ms.length+1)).flatMap (fun i=>
  (pool (chartAt ms i) rev).map (fun j=>(i,j)))

private theorem chart_count (ms:List Bool) (i:Nat) (hi:i≤ms.length) :
    count (chartAt ms i)=3+(if i=0 then 1 else 0)+(if i=ms.length then 2 else 0) := by
  have ⟨w,e⟩:=StripAxial.slot_status ms i hi
  cases h:chartAt ms i with | mk a b=>
    rw [h] at w e;cases a <;> cases b <;> simp [count] at w e ⊢ <;> (repeat' split) <;> omega

private theorem total_count (a len n:Nat) (eq:a+len=n+1) (nonempty:0<len) :
    ((List.range' a len).map (fun i=>3+(if i=0 then 1 else 0)+(if i=n then 2 else 0))).sum=
    3*len+(if a=0 then 1 else 0)+2 := by
  induction len generalizing a with
  | zero=>omega
  | succ l ih=>
    cases l with
    | zero=>
      have h:a=n:=by omega
      subst a;simp [List.range'_succ]
    | succ l=>
      have head:a≠n:=by omega
      have tail:=ih (a+1) (by omega) (by omega)
      simp only [List.range'_succ,List.map_cons,List.sum_cons,if_neg head] at *
      rw [tail];simp;split <;> omega

theorem site_count (ms:List Bool) (rev:Bool) : (inventory ms rev).length=3*(ms.length+1)+3 := by
  have each (xs:List Nat) (bounded:∀i∈xs,i≤ms.length) :
      (xs.flatMap (fun i=>(pool (chartAt ms i) rev).map (fun j=>(i,j)))).length=
      (xs.map (fun i=>3+(if i=0 then 1 else 0)+(if i=ms.length then 2 else 0))).sum:=by
    induction xs with
    | nil=>rfl
    | cons a xs ih=>
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.map_cons,List.sum_cons,slots,chart_count ms a (bounded _ (by simp))]
      rw [ih (fun i hi=>bounded i (by simp [hi]))]
  unfold inventory;rw [each _ (fun i h=>by have := List.mem_range.mp h;omega),List.range_eq_range']
  have e:=total_count 0 (ms.length+1) ms.length (by omega) (by omega);simpa using e

theorem exactly (ms:List Bool) (rev:Bool) (i j:Nat) :
    (i,j)∈inventory ms rev ↔ ∃d:Site ms rev,d.val.place=i ∧ d.val.index=j := by
  constructor
  · intro h
    obtain ⟨a,ha,put⟩:=List.mem_flatMap.mp h
    obtain ⟨b,hb,eq⟩:=List.mem_map.mp put;obtain ⟨rfl,rfl⟩:=Prod.mk.inj eq
    obtain ⟨v,sel⟩:=List.mem_filter.mp hb
    have conditions:=sel
    simp only [selected,Bool.and_eq_true,decide_eq_true_eq] at conditions
    have bounds:=conditions.1.1
    exact ⟨⟨⟨a,b,Nat.le_of_lt_succ (List.mem_range.mp ha),bounds.1,bounds.2⟩,sel⟩,rfl,rfl⟩
  · rintro ⟨⟨d,sel⟩,rfl,rfl⟩
    exact List.mem_flatMap.mpr ⟨d.place,List.mem_range.mpr (by have:=d.present;omega),List.mem_map.mpr ⟨d.index,List.mem_filter.mpr ⟨List.mem_range.mpr d.valid,sel⟩,rfl⟩⟩

theorem inventory_unique (ms:List Bool) (rev:Bool) : (inventory ms rev).Nodup := by
  have glued (xs:List Nat) (nd:xs.Nodup) : (xs.flatMap (fun i=>(pool (chartAt ms i) rev).map (fun j=>(i,j)))).Nodup := by
    induction xs with
    | nil=>simp
    | cons a xs ih=>
      rw [List.flatMap_cons,List.nodup_append]
      refine ⟨List.pairwise_map.mpr ((List.filter_sublist.nodup (List.nodup_range)).imp (fun ne eq=>ne (congrArg Prod.snd eq))),
        ih (List.nodup_cons.mp nd).2,?_⟩
      intro x hx y hy eq
      obtain ⟨j,_,rfl⟩:=List.mem_map.mp hx
      obtain ⟨b,hb,h⟩:=List.mem_flatMap.mp hy
      obtain ⟨k,_,rfl⟩:=List.mem_map.mp h
      have same:a=b:=congrArg Prod.fst eq
      exact (List.nodup_cons.mp nd).1 (same.symm ▸ hb)
  exact glued _ List.nodup_range

end MuThree.OrdinaryNegativeLegs
