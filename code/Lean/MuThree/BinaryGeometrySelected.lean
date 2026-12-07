import MuThree.BinaryGeometryPigment

/-! ## The actual selected faces and surviving matching

Each red corner has a unique exposed representative. It indexes an actual
face orbit of the decorated web, and the two sides of the across-edge at
a polygon side are precisely the selected faces at that side's endpoints.
Polygon-cycle links have a polygon or the exterior on one side. At a marked
link the only edges not belonging to a selected boundary are its two
pendant legs, paired at their common corner in the reduction.
-/

namespace MuThree.BinaryGeometry.Selected
open BinaryRail MuThree.BinaryGeometry.Web MuThree.BinaryGeometry.Disk
open MuThree.BinaryGeometry.Cells MuThree.BinaryGeometry.Expansion
open MuThree.BinaryGeometry.Marked MuThree.BinaryGeometry.Rim MuThree.BinaryGeometry.WebFaces

/-- Every corner of the sewn disk has a unique outgoing exposed-side
representative. This descends through the endpoint identifications. -/
def cornerKey (c : Disk.Cells I) : Disk.Vertex c → Exposed c :=
  Quot.lift (anchor c) (by
    intro i j eq
    cases eq with
    | along h => exact same_corner c id _ h)

theorem cornerKey_at (c : Disk.Cells I) (x : Exposed c) :
    cornerKey c ((sewn c).tail (.inside x.val)) = x := by
  change anchor c x.val=x
  simp [anchor,x.property]

theorem cornerKey_inverse (c : Disk.Cells I) (v : Disk.Vertex c) :
    (sewn c).tail (.inside (cornerKey c v).val) = v := by
  induction v using Quot.inductionOn with
  | h i =>
    change Quot.mk (Ident c) (anchor c i).val = Quot.mk _ i
    by_cases h : c.glued i
    · simpa [anchor,h] using (Quot.sound (Ident.along i h)).symm
    · simp [anchor,h]

inductive FaceId (p : Layout) where
  | polygon (f : Face)
  | exterior
  | selected (x : Exposed (binary p))

def label (p : Layout) (h : Darts (binary p)) : FaceId p :=
  match h.2 with
  | .forward => match h.1 with | .inside s => .polygon s.val.1 | .rim _ => .exterior
  | .backward => .selected (cornerKey _ ((sewn _).tail h.1))
  | .across => .selected (cornerKey _ ((sewn _).tail ((sewn _).reverse h.1)))

theorem label_step (p : Layout) (h : Darts (binary p)) :
    label p ((sewn _).faceStep h) = label p h := by
  cases h with
  | mk d dir =>
    cases dir with
    | across => rfl
    | forward => cases d <;> rfl
    | backward =>
      change FaceId.selected (cornerKey _ ((sewn _).tail ((sewn _).reverse ((sewn _).prev d)))) = _
      rw [←(sewn _).endpoint, (sewn _).next_prev]
      rfl

abbrev webLabel (p : Layout) (s : Slot (weight (binary p) (marks p))) := label p s.old

theorem expanded_label_step (p : Layout) (s : Slot (weight (binary p) (marks p))) :
    webLabel p (boundaryStep (binary p) (marks p) s) = webLabel p s := by
  unfold boundaryStep Expansion.step
  split
  · rfl
  · exact label_step p s.old

theorem orbit_label (p : Layout) {s t : Slot (weight (binary p) (marks p))}
    (h : Orbit (boundaryStep (binary p) (marks p)) s t) : webLabel p s=webLabel p t := by
  induction h with
  | refl => rfl
  | edge s => exact (expanded_label_step p s).symm
  | symm _ ih => exact ih.symm
  | trans _ _ ih ij => exact ih.trans ij

def representative (p : Layout) (x : Exposed (binary p)) :=
  first _ (positive (binary p) (marks p)) (.rim x,.across)

theorem label_representative (p : Layout) (x : Exposed (binary p)) :
    webLabel p (representative p x) = .selected x :=
  congrArg FaceId.selected (cornerKey_at (binary p) x)

private theorem stage_start (p : Layout) (z : Slot (weight (binary p) (marks p))) :
    Orbit (boundaryStep (binary p) (marks p)) z (first _ (positive _ (marks p)) z.old) := by
  rcases z with ⟨e,i,hi⟩
  have reach := orbit_iter (boundaryStep _ (marks p)) i (first _ (positive _ (marks p)) e)
  simpa [boundaryStep,partial_run _ _ _ _ _ hi] using reach.symm

private theorem lifted_step (p : Layout) (d : Darts (binary p)) (n : Nat) :
    Orbit (boundaryStep _ (marks p)) (first _ (positive _ (marks p)) d)
      (first _ (positive _ (marks p)) (iter (sewn _).faceStep n d)) := by
  have h := orbit_iter (boundaryStep _ (marks p))
    (cost (sewn _).faceStep (weight _ (marks p)) d n) (first _ (positive _ (marks p)) d)
  simpa [boundaryStep,whole_runs] using h

/-- This is an equivalence of actual face orbits in the refined walk,
including the right cap, subdivisions, and legs, with the corners indexed
by exposed sides. It is independent of any finite sample of drawings. -/
theorem selected_orbit_iff (p : Layout) (s : Slot (weight (binary p) (marks p)))
    (x : Exposed (binary p)) :
    webLabel p s = .selected x ↔ Orbit (boundaryStep _ (marks p)) s (representative p x) := by
  constructor
  · intro mark
    let c := binary p
    have start := stage_start p s
    have follow (d : Disk.Dart c) (path : Orbit (boundaryStep _ (marks p)) s
        (first _ (positive _ (marks p)) (d,.across))) :
        Orbit (boundaryStep _ (marks p)) s (representative p x) := by
      obtain ⟨k,_,y,eq⟩ := every_corner_meets_rim c d
      have reach := lifted_step p (d,.across) (2*k)
      rw [(corner_walk (sewn c) k d).1, eq] at reach
      have h : Orbit _ s (representative p y) := path.trans reach
      have eqId := orbit_label p h
      rw [mark,label_representative] at eqId
      obtain rfl := FaceId.selected.inj eqId
      exact h
    cases eq : s.old with
    | mk d dir =>
      cases dir with
      | across => exact follow d (by simpa [eq] using start)
      | backward =>
        apply follow ((sewn c).prev d)
        have step1 := lifted_step p (d,.backward) 1
        rw [eq] at start
        exact start.trans step1
      | forward =>
        change label p s.old = .selected x at mark
        rw [eq] at mark
        cases d <;> contradiction
  · intro path
    exact (orbit_label p path).trans (label_representative p x)

theorem distinct_selected_faces (p : Layout) (x y : Exposed (binary p)) :
    Orbit (boundaryStep _ (marks p)) (representative p x) (representative p y) ↔ x=y := by
  rw [←selected_orbit_iff,label_representative,FaceId.selected.injEq]

/-- Both sides of every across-edge are selected. Their labels recover the
two endpoints of the original polygon side. -/
theorem across_endpoints (p : Layout) (d : Disk.Dart (binary p)) :
    label p (d,.across) =
      .selected (cornerKey _ ((sewn _).tail ((sewn _).reverse d))) ∧
    label p ((sewn _).partner (d,.across)) =
      .selected (cornerKey _ ((sewn _).tail d)) := by
  refine ⟨rfl,?_⟩
  change FaceId.selected (cornerKey _ ((sewn _).tail ((sewn _).reverse ((sewn _).reverse d)))) = _
  rw [(sewn _).reverse_reverse]

theorem cycle_has_unselected_side (p : Layout) (d : Disk.Dart (binary p)) :
    ∀ x, label p (d,.forward) ≠ .selected x := by
  cases d <;> intro x <;> simp [label]

end MuThree.BinaryGeometry.Selected
