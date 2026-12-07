import MuThree.BinaryGeometryPrismFold
import MuThree.Prisms

/-! The full polygon and seam inventories, with their actual perimeters.
The prism degree lost per sewn tripod is three. The resulting core degree
is exactly the physical marked-corner count. -/
namespace MuThree.BinaryGeometry.Perimeters
open BinaryRail MuThree.BinaryGeometry.Cells MuThree.BinaryGeometry.Numbering
open MuThree.BinaryGeometry.Schedule MuThree.BinaryGeometry.PrismFold

def joinTag : Tag → Join | .A j t => .ear j t | .D j => .rung (j+1)

def joins (w : List Move) : List Join := [.rung 0,.rung (ofWord w).gaps] ++ (phases w).map joinTag

theorem joins_exact (w : List Move) (j : Join) : j∈joins w ↔ (ofWord w).validJoin j := by
  let p := ofWord w
  constructor
  · intro h
    rcases List.mem_append.mp h with h | h
    · simp at h
      rcases h with rfl | rfl <;> simp [Layout.validJoin]
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
      have hv := (phase_iff w t).mp ht
      cases t with | A j t => exact hv | D j => exact Nat.le_of_lt hv
  · intro v
    cases j with
    | ear j t => exact List.mem_append_right _ (List.mem_map.mpr ⟨.A j t,(phase_iff w _).mpr v,rfl⟩)
    | rung j =>
      change j≤p.gaps at v
      cases j with
      | zero => simp [joins]
      | succ j =>
        by_cases last : j+1=p.gaps
        · apply List.mem_append_left; simp [last,p]
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨.D j,(phase_iff w _).mpr (by change j+1<p.gaps;omega),rfl⟩)

theorem joins_nodup (w : List Move) : (joins w).Nodup := by
  let p := ofWord w
  have pos := p.nonempty
  apply List.nodup_append.mpr
  refine ⟨by simp [show (0:Nat)≠(ofWord w).gaps by exact Nat.ne_of_lt pos],?_,?_⟩
  · apply List.pairwise_map.mpr
    apply (tags_nodup 0 (heights w)).imp
    intro t s ne eq
    cases t <;> cases s <;> simp_all [joinTag]
  · intro a ha b hb eq
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hb
    have hv := (phase_iff w t).mp ht
    cases t with
    | A j k => simp [eq,joinTag] at ha
    | D j =>
      change j+1<(ofWord w).gaps at hv
      simp [eq,joinTag] at ha
      omega

theorem joins_length (w : List Move) : (joins w).length=2+w.length := by
  have e := congrArg List.length (phase_moves w)
  simp [joins] at *; omega

def earsOnly : Tag → Option Face | .A j t => some (.ear j t) | .D _ => none

def faces (w : List Move) : List Face :=
  (List.range (ofWord w).gaps).map Face.base ++ [.left,.right] ++ (phases w).filterMap earsOnly

theorem faces_exact (w : List Move) (f : Face) : f∈faces w ↔ (ofWord w).validFace f := by
  simp only [faces,List.mem_append,List.mem_map,List.mem_filterMap,List.mem_range]
  constructor
  · rintro ((⟨j,hj,rfl⟩|hf)|⟨t,ht,h⟩)
    · exact hj
    · simp at hf; rcases hf with rfl|rfl <;> trivial
    · have hv := (phase_iff w t).mp ht
      cases t <;> simp [earsOnly] at h
      subst f; exact hv
  · intro v
    cases f with
    | base j => exact Or.inl (Or.inl ⟨j,v,rfl⟩)
    | left | right => exact Or.inl (Or.inr (by simp))
    | ear j t => exact Or.inr ⟨.A j t,(phase_iff w _).mpr v,rfl⟩

private theorem tag_ears (ts : List Tag) : ts.Nodup → (ts.filterMap earsOnly).Nodup := by
  intro nd
  induction ts with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    cases t with
    | D j => simpa [earsOnly] using ih tail
    | A j k =>
      simp only [List.filterMap_cons,earsOnly,List.nodup_cons]
      refine ⟨?_,ih tail⟩
      intro m
      obtain ⟨u,hu,e⟩ := List.mem_filterMap.mp m
      cases u <;> simp [earsOnly] at e
      obtain ⟨rfl,rfl⟩ := e
      exact fresh hu

theorem distinct_faces (w : List Move) : (faces w).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨?_,tag_ears _ (tags_nodup 0 _),?_⟩
  · apply List.nodup_append.mpr
    refine ⟨List.pairwise_map.mpr (List.nodup_range.imp (fun ne eq => ne (Face.base.inj eq))),by decide,?_⟩
    intro a ha b hb eq
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    simp at hb; rcases hb with rfl|rfl <;> contradiction
  · intro a ha b hb eq
    obtain ⟨t,_,e⟩ := List.mem_filterMap.mp hb
    cases t <;> simp [earsOnly] at e
    subst b; subst a
    simp at ha


def halfExcess (p : Layout) : Face → Nat | .base j => p.height j | _ => 0

theorem face_size (p : Layout) (f : Face) : p.size f=6+2*halfExcess p f := by cases f <;> simp [Layout.size,halfExcess,Nat.add_comm]

theorem base_heights (w : List Move) : (List.range (ofWord w).gaps).map (ofWord w).height=heights w := by
  apply List.ext_getElem
  · simp [ofWord]
  · intro i h h'
    simp [ofWord,List.getElem?_eq_getElem h']

theorem ear_lengths (ts : List Tag) : (ts.filterMap earsOnly).length=(ts.map Tag.move).count .A := by
  induction ts with | nil => rfl | cons t ts ih => cases t <;> simp [earsOnly,Tag.move,ih]

theorem ears_zero (p : Layout) (ts : List Tag) :
    (ts.filterMap earsOnly).map (halfExcess p) = List.replicate (ts.filterMap earsOnly).length 0 := by
  induction ts with | nil => rfl | cons t ts ih => cases t <;> simp [earsOnly,halfExcess,ih,List.replicate_succ]

def profile (w : List Move) := (faces w).map (halfExcess (ofWord w))

theorem actual_profile (w : List Move) : profile w=heights w++List.replicate (w.count .A+2) 0 := by
  simp only [profile,faces,List.map_append,List.map_map,ears_zero,ear_lengths,phase_moves]
  rw [show halfExcess (ofWord w) ∘ Face.base=(ofWord w).height from rfl,base_heights]
  simp [halfExcess,List.replicate_succ,List.append_assoc]

theorem monic_core (w : List Move) : MuThree.Prisms.Monic (MuThree.Prisms.core (profile w))
    (12+5*(w.count .A:Int)+3*(w.count .D:Int)) := by
  have sum (as : List Nat) : (as.map fun k => 3+2*k).sum=3*as.length+2*as.sum := by
    induction as with | nil => simp | cons a as ih => simp [ih];omega
  have summed (xs ys : List Nat) : (xs++ys).sum=xs.sum+ys.sum := by
    induction xs with | nil => simp | cons x xs ih => simp [ih,Nat.add_assoc]
  have marks : MuThree.Prisms.marks (profile w)=12+5*w.count .A+3*w.count .D := by
    rw [MuThree.Prisms.marks,sum,actual_profile]
    simp [summed,(run_counts w).1,(run_counts w).2]; omega
  simpa [marks] using MuThree.Prisms.core_monic (profile w)

end MuThree.BinaryGeometry.Perimeters
