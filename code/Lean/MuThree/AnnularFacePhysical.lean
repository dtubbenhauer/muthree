import MuThree.AnnularFacePerimeters

/-! Face census of the swept annular ribbon in Appendix B. The atlas
indexes its radial face cycles without repetitions. Perimeters are read
by summing the genuine trivalent vertices encountered by those cycles. -/
set_option Elab.async false
namespace MuThree.Annular.Faces
open Leg Direction

inductive Region | forward (t:Nat) | lower | mixed | upper | backward (t:Nat)
  deriving DecidableEq,Repr,Inhabited
def regions (m:Nat) := (List.range (m-2)).map Region.forward ++ [.lower,.mixed,.upper] ++ (List.range (m-2)).map Region.backward
def group (m:Nat) : Region→List Sector
  | .forward t=>(fStops m (t+1)).map (Sector.forward t)
  | .lower=>(List.range (m-1)).map Sector.lower
  | .mixed=>[.mixed]
  | .upper=>(List.range m).map Sector.upper
  | .backward t=>(bStops m (t+1)).map (Sector.backward t)
def regionOf : Sector→Region
  | .forward t _=>.forward t
  | .lower _=>.lower
  | .mixed=>.mixed
  | .upper _=>.upper
  | .backward t _=>.backward t
def atlas (m:Nat) := (regions m).flatMap (group m)

private theorem image_distinct {α β:Type} (xs:List α) (f:α→β) (inj:∀{a b},f a=f b → a=b)
    (h:xs.Nodup) : (xs.map f).Nodup:=List.pairwise_map.mpr (h.imp (fun n e=>n (inj e)))

private theorem regions_distinct (m:Nat) : (regions m).Nodup := by
  have f:=image_distinct (List.range (m-2)) Region.forward (by intro a b h;cases h;rfl) List.nodup_range
  have b:=image_distinct (List.range (m-2)) Region.backward (by intro a b h;cases h;rfl) List.nodup_range
  simp [regions,List.nodup_append,f,b]

private theorem correct_group (m:Nat) (r:Region) (f:Sector) (h:f∈group m r) : regionOf f=r := by
  cases r <;> simp [group] at h
  all_goals first | obtain ⟨_,_,rfl⟩:=h;rfl | subst f;rfl

theorem atlas_distinct (m:Nat) : (atlas m).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro r hr
    cases r with
    | forward t=>
      apply image_distinct _ _ (by intro x y h;cases h;rfl)
      have ht:t<m-2:=by simpa [regions] using hr
      simp [fStops,List.nodup_cons,List.nodup_range'];omega
    | lower=>exact image_distinct _ _ (by intro a b h;cases h;rfl) List.nodup_range
    | mixed=>simp [group]
    | upper=>exact image_distinct _ _ (by intro a b h;cases h;rfl) List.nodup_range
    | backward t=>
      apply image_distinct _ _ (by intro x y h;cases h;rfl)
      unfold bStops;split
      next h=>
        apply List.nodup_append.mpr;refine ⟨List.nodup_range,by simp,?_⟩
        intro x hx y hy;simp at hx hy;omega
      next=>simp [List.nodup_range]
  · apply (regions_distinct m).imp
    intro a b ne x hx y hy same
    subst y;exact ne ((correct_group m a x hx).symm.trans (correct_group m b x hy))

private theorem group_entry {m:Nat} (r:Region) (hr:r∈regions m) (f:Sector) :
    f∈group m r ↔ regionOf f=r ∧ validSector m f := by
  cases r <;> cases f <;> simp [group,regionOf,validSector] at *
  all_goals first
    | constructor <;> intro h <;> omega
    | (have ht:=hr;simp [regions] at ht
       first | rw [f_stops _ _ _ (by omega)];unfold fActive;omega | rw [b_stops];unfold bActive;omega)

theorem atlas_exact {m:Nat} (hm:4≤m) (f:Sector) : f∈atlas m ↔ validSector m f := by
  constructor
  · intro h;obtain ⟨r,hr,inside⟩:=List.mem_flatMap.mp h;exact ((group_entry r hr f).mp inside).2
  · intro h
    have hr:regionOf f∈regions m:=by
      cases f <;> simp [regionOf,regions,validSector] at * <;> omega
    exact List.mem_flatMap.mpr ⟨_,hr,(group_entry _ hr f).mpr ⟨rfl,h⟩⟩

private theorem region_lengths (m:Nat) (hm:4≤m) (r:Region) (hr:r∈regions m) :
    (group m r).map (measure m)=match r with
      | .forward t=>forwardBand m t
      | .lower=>(List.range (m-1)).map (lowerReverse m)
      | .mixed=>[mixedReverse m]
      | .upper=>(List.range m).map (upperReverse m)
      | .backward t=>backwardBand m t := by
  cases r with
  | forward t=>
    have ht:t+3≤m:=by simp [regions] at hr;omega
    apply List.map_map.trans
    exact List.map_congr_left (fun a h=>forward_measure ht ((f_stops _ _ _ (by omega)).mp h))
  | lower=>
    apply List.map_map.trans
    exact List.map_congr_left (fun a h=>lower_measure hm (by have k:=List.mem_range.mp h;omega))
  | mixed=>simp [group,mixed_measure hm]
  | upper=>
    apply List.map_map.trans;exact List.map_congr_left (fun a h=>upper_measure hm (List.mem_range.mp h))
  | backward t=>
    have ht:t+3≤m:=by simp [regions] at hr;omega
    apply List.map_map.trans
    exact List.map_congr_left (fun a h=>backward_measure hm ht ((b_stops _ _ _).mp h))

private theorem layers_eq (f:Nat→List Nat) (k:Nat) : layers f k=(List.range k).flatMap f := by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [layers,List.range_succ,List.flatMap_append,ih]

theorem atlas_perimeters {m:Nat} (hm:4≤m) : (atlas m).map (measure m)=interiorLengths m := by
  let len:Region→List Nat
    | .forward t=>forwardBand m t
    | .lower=>(List.range (m-1)).map (lowerReverse m)
    | .mixed=>[mixedReverse m]
    | .upper=>(List.range m).map (upperReverse m)
    | .backward t=>backwardBand m t
  have h : ((regions m).map (fun r=>(group m r).map (measure m)))=(regions m).map len :=
    List.map_congr_left (fun r hr=>by cases r <;> exact region_lengths m hm _ hr)
  rw [atlas,List.map_flatMap]
  have eq:=(congrArg List.flatten h)
  change (regions m).flatMap _=(regions m).flatMap len at eq
  rw [eq]
  simp [len,regions,interiorLengths,reverseBand,List.flatMap_append,List.flatMap_map,layers_eq,List.append_assoc]

/-- An orbit which stays horizontal on a full rail passes every angular
key. Every such rail has a real downward and upward attachment at 0.
At a partial end the E,N,W,S successor leaves the open path. -/
theorem horizontal_exit {m:Nat} (hm:4≤m) (r:RowKind) (eastward:Bool) :
    ∃p:Node, activeAt m r p.2 p.1=true ∧
      turn (portDirections m r p) (approach eastward)≠along eastward := by
  cases eastward with
  | true=>
    refine ⟨(0,inward),?_,?_⟩
    · cases r <;> simp [activeAt,fActive,bActive] <;> omega
    · have h:activeAt m r inward 0=true:=by cases r <;> simp [activeAt,fActive,bActive] <;> omega
      rw [horizontal_turn m hm r (0,inward) true h];simp [blocker,h,along]
  | false=>
    refine ⟨(0,outward),?_,?_⟩
    · cases r <;> simp [activeAt,fActive,bActive] <;> omega
    · have h:activeAt m r outward 0=true:=by cases r <;> simp [activeAt,fActive,bActive] <;> omega
      rw [horizontal_turn m hm r (0,outward) false h];simp [blocker,h,along]

theorem boundary_attachments {m:Nat} (hm:4≤m) (i:Nat) (site:i<period m) :
    (activeAt m (.forward 0) inward i=true ↔ i=0) ∧ activeAt m (.backward (m-2)) outward i=true := by
  simp [activeAt,fActive,bActive,period] at *;omega

/-- The face census counts each closed first-return walk once, using
only genuine trivalent vertices in its degree, for every m≥4. -/
theorem physical_annular_face_census {m:Nat} (hm:4≤m) :
    let faces:=atlas m
    faces.Nodup ∧ (∀f∈faces,closedSteps m (orbit m f)) ∧
    (∀w,validWire m w → ∃f,f∈faces ∧ w∈orbit m f ∧ ∀g∈faces,w∈orbit m g → g=f) ∧
    (faces.map (measure m)).count 5=3 ∧ (faces.map (measure m)).count 6=2*m*m-m-7-2*(m%2) ∧
    (faces.map (measure m)).count 7=2+m%2 ∧ ∀n∈faces.map (measure m),n=5 ∨ n=6 ∨ n=7 := by
  dsimp only
  rw [atlas_perimeters hm]
  refine ⟨atlas_distinct _,fun f h=>orbit_is_face _ hm f ((atlas_exact hm f).mp h),?_,annular_face_census _ hm⟩
  intro w h
  obtain ⟨f,v,_,hit,uniq⟩:=unique_face_at_wire hm w h
  exact ⟨f,(atlas_exact hm f).mpr v,hit,fun g v' hit'=>uniq g ((atlas_exact hm g).mp v') hit'⟩

end MuThree.Annular.Faces
