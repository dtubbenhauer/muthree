import MuThree.BinaryGeometryConnected

/-! A logarithmic bound for the *actual expanded face orbits*. A flag is
specified by a side of an actual polygon, its inside/rim bank, one of the
three hub ports, and at most seven positions on a subdivided link. Taking
face orbits can only reduce the size of this finite covering list. -/
namespace MuThree.BinaryGeometry.Size
open BinaryRail MuThree.BinaryGeometry.Cells MuThree.BinaryGeometry.Web MuThree.BinaryGeometry.Disk
open MuThree.BinaryGeometry.Expansion MuThree.BinaryGeometry.Marked MuThree.BinaryGeometry.WebFaces
open MuThree.BinaryGeometry.Perimeters MuThree.BinaryGeometry.Traversal MuThree.BinaryGeometry.Matching
open MuThree.BinaryGeometry.MarkedCensus

abbrev WebSlot (p : Layout) := Slot (weight (binary p) (marks p))

def facesRel (p : Layout) : Setoid (WebSlot p) :=
  ⟨Orbit (boundaryStep (binary p) (marks p)),fun x => .refl x,fun h => h.symm,fun h k => h.trans k⟩

abbrev FaceOrbit (p : Layout) := Quotient (facesRel p)
abbrev Code := (Face × Nat) × Bool × Port × Nat

def slotCode (p : Layout) (s : WebSlot p) : Code :=
  match s.old.1 with
  | .inside i => (i.val,true,s.old.2,s.index)
  | .rim x => (x.val.val,false,s.old.2,s.index)

theorem code_inj (p : Layout) (s t : WebSlot p) (h : slotCode p s=slotCode p t) : s=t := by
  obtain ⟨⟨d,a⟩,i,hi⟩ := s; obtain ⟨⟨e,b⟩,j,hj⟩ := t
  cases d <;> cases e <;> simp [slotCode] at h
  all_goals obtain ⟨eq,rfl,rfl⟩ := h
  · congr 3; exact Subtype.ext eq
  · congr 3; exact Subtype.ext (Subtype.ext eq)

def places (w : List Move) := (faces w).flatMap (fun f => (List.range ((ofWord w).size f)).map (f,·))

def combinations (s : Face × Nat) : List Code :=
  [true,false].flatMap fun b => [Port.across,Port.forward,Port.backward].flatMap fun k => (List.range 7).map (fun i => (s,b,k,i))

def possible (w : List Move) := (places w).flatMap combinations

private theorem all_codes (w : List Move) (s : WebSlot (ofWord w)) : slotCode _ s∈possible w := by
  let p := ofWord w
  have location (i : Side p) : i.val∈places w := by
    apply List.mem_flatMap.mpr
    exact ⟨i.val.1,(faces_exact _ _).mpr i.property.1,List.mem_map.mpr ⟨i.val.2,List.mem_range.mpr i.property.2,rfl⟩⟩
  have room (i : Nat) (h : i<7) (s : Face×Nat) (b : Bool) (k : Port) : (s,b,k,i)∈combinations s := by
    apply List.mem_flatMap.mpr
    refine ⟨b,by cases b <;> simp,List.mem_flatMap.mpr ⟨k,by cases k <;> simp,List.mem_map.mpr ⟨i,List.mem_range.mpr h,rfl⟩⟩⟩
  obtain ⟨⟨d,k⟩,i,hi⟩ := s
  have max : i<7 := by
    cases d <;> cases k <;> simp [weight,insideRoute,outsideRoute] at hi <;> try omega
    all_goals split at hi <;> omega
  cases d with
  | inside u => exact List.mem_flatMap.mpr ⟨u.val,location u,room _ max _ _ _⟩
  | rim x => exact List.mem_flatMap.mpr ⟨x.val.val,location x.val,room _ max _ _ _⟩

private theorem length_chunks (xs : List A) (f : A→List B) (n : Nat) (all : ∀ x, (f x).length=n) :
    (xs.flatMap f).length=xs.length*n := by
  induction xs with | nil => simp | cons x xs ih => simp [all,ih,Nat.add_mul,Nat.add_comm]

theorem slots_bound (w : List Move) : (possible w).length=42*(18+8*w.count .A+6*w.count .D) := by
  have pieces (fs : List Face) : (fs.flatMap (fun f => (List.range ((ofWord w).size f)).map (f,·))).length=
      (fs.map ((ofWord w).size)).sum := by induction fs with | nil => rfl | cons f fs ih => simp [ih]
  rw [possible,length_chunks _ _ 42 (by intro x; rfl),places,pieces]
  have sizes : (faces w).map (ofWord w).size=(profile w).map (fun k => 6+2*k) := by simp [profile,List.map_map,Function.comp_def,face_size]
  have sums (xs : List Nat) : (xs.map (fun k => 6+2*k)).sum=6*xs.length+2*xs.sum := by induction xs with | nil => simp | cons x xs ih => simp [ih]; omega
  have plus (xs ys : List Nat) : (xs++ys).sum=xs.sum+ys.sum := by induction xs with | nil => simp | cons x xs ih => simp [ih,Nat.add_assoc]
  rw [sizes,sums,actual_profile]
  simp [plus,(run_counts w).1,(run_counts w).2]; omega

theorem faces_bound (w : List Move) :
    ∃ fs : List (FaceOrbit (ofWord w)), fs.length≤42*(18+8*w.count .A+6*w.count .D) ∧ ∀ f, f∈fs := by
  classical
  let p := ofWord w
  let pick (c : Code) : Option (FaceOrbit p) :=
    if h : ∃ s : WebSlot p, slotCode p s=c then some (Quotient.mk _ (Classical.choose h)) else none
  refine ⟨(possible w).filterMap pick, Nat.le_trans (List.length_filterMap_le ..) (Nat.le_of_eq (slots_bound w)),?_⟩
  intro f
  induction f using Quotient.inductionOn with
  | _ s =>
    apply List.mem_filterMap.mpr
    have good : ∃ t : WebSlot p, slotCode p t=slotCode p s := ⟨s,rfl⟩
    refine ⟨slotCode p s,all_codes w s,?_⟩
    change (if h : ∃ t : WebSlot p, slotCode p t=slotCode p s then some (Quotient.mk (facesRel p) (Classical.choose h)) else none)=_
    rw [dif_pos good,code_inj p _ s (Classical.choose_spec good)]

theorem physical_log_bounds (n : Nat) (hn : 4≤n) :
    let w := wordFor n
    let p := ofWord w
    (∃ ends : List (Leg p), ends.length≤16*((n-2).log2+1)-2 ∧ ∀ e, e∈ends) ∧
    (∃ fs : List (FaceOrbit p), fs.length≤756+588*(n-2).log2 ∧ ∀ f, f∈fs) := by
  let w := wordFor n
  obtain ⟨xs,_,len,all⟩ := marked_corner_census w
  refine ⟨?_,?_⟩
  · let both (x : MarkedCorner (ofWord w)) : List (Leg (ofWord w)) := [(x,.left),(x,.right)]
    refine ⟨xs.flatMap both,?_,?_⟩
    · have budget := leg_budget n hn
      rw [length_chunks _ _ 2 (fun _ => rfl),len]
      change 24+10*w.count .A+6*w.count .D≤_ at budget
      omega
    · rintro ⟨x,b⟩; exact List.mem_flatMap.mpr ⟨x,all x,by cases b <;> simp [both]⟩
  · obtain ⟨fs,size,all⟩ := faces_bound w
    obtain ⟨_,a,d⟩ := prefix_invariants (n-2) (by omega)
    change w.count .A+1=(n-2).log2 at a
    change w.count .D≤(n-2).log2 at d
    exact ⟨fs,by omega,all⟩

end MuThree.BinaryGeometry.Size
