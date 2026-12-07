import MuThree.BinaryGeometryRim

/-! ## Exhaustion of face walks

Every half-edge in the subdivided web belongs either to the unique exterior
orbit or to a corner or polygon-cell orbit already counted. The first-return
period is invariant under movement in an orbit because the refined walk is
injective.
-/
namespace MuThree.BinaryGeometry.WebFaces

open BinaryRail MuThree.BinaryGeometry.Web MuThree.BinaryGeometry.Disk
open MuThree.BinaryGeometry.Cells MuThree.BinaryGeometry.Expansion
open MuThree.BinaryGeometry.Marked MuThree.BinaryGeometry.Rim

inductive Orbit (f : H → H) : H → H → Prop where
  | refl (x) : Orbit f x x
  | edge (x) : Orbit f x (f x)
  | symm {x y} : Orbit f x y → Orbit f y x
  | trans {x y z} : Orbit f x y → Orbit f y z → Orbit f x z

theorem orbit_iter (f : H → H) (n : Nat) (x : H) : Orbit f x (iter f n x) := by
  induction n with
  | zero => exact .refl x
  | succ n ih => exact .trans ih (.edge _)

private theorem iter_commute (f : H → H) (n : Nat) (x : H) : iter f n (f x) = f (iter f n x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

private theorem period_shift (f : H → H) (inj : ∀ a b, f a=f b → a=b) (x : H) (n : Nat) :
    Period f x n ↔ Period f (f x) n := by
  have eq (k : Nat) : iter f k (f x)=f x ↔ iter f k x=x := by
    rw [iter_commute]
    exact ⟨inj _ _,congrArg f⟩
  simp [Period,eq]

theorem period_in_orbit (f : H → H) (inj : ∀ a b, f a=f b → a=b)
    (n : Nat) (path : Orbit f x y) : Period f x n ↔ Period f y n := by
  induction path with
  | refl => rfl
  | edge => exact period_shift _ inj _ n
  | symm _ ih => exact ih.symm
  | trans _ _ ih ij => exact ih.trans ij

private theorem step_injective (f : H → H) (inj : ∀ a b, f a=f b → a=b)
    (w : H → Nat) (hw : ∀ e,0<w e) (x y : Slot w)
    (h : step f w hw x=step f w hw y) : x=y := by
  rcases x with ⟨a,i,hi⟩
  rcases y with ⟨b,j,hj⟩
  unfold Expansion.step at h
  have force := inj a b
  split at h <;> split at h <;> simp_all [first] <;> grind

private theorem core_injective (c : Disk.Cells I) (x y : Darts c)
    (h : (sewn c).faceStep x = (sewn c).faceStep y) : x=y := by
  have h1 := (Prod.mk.inj h).1
  have h2 := (Prod.mk.inj h).2
  have turn_inj (x y : Port) (eq : turn x = turn y) : x=y := by cases x <;> cases y <;> simp_all [turn]
  have eqPartner : (sewn c).partner x = (sewn c).partner y := Prod.ext h1 (turn_inj _ _ h2)
  simpa [partner_involution] using congrArg (sewn c).partner eqPartner

private theorem orbit_expand (f : H → H) (w : H → Nat) (hw : ∀ e,0<w e)
    (p : Orbit f x y) : Orbit (step f w hw) (first w hw x) (first w hw y) := by
  induction p with
  | refl => exact .refl _
  | edge e =>
    have path := orbit_iter (step f w hw) (w e) (first w hw e)
    simpa [local_run] using path
  | symm _ ih => exact .symm ih
  | trans _ _ ih ij => exact .trans ih ij

private theorem orbit_stage (f : H → H) (w : H → Nat) (hw : ∀ e,0<w e) (z : Slot w) :
    Orbit (step f w hw) z (first w hw z.old) := by
  obtain ⟨e,i,hi⟩ := z
  have path := orbit_iter (step f w hw) i (first w hw e)
  simpa [partial_run _ _ _ e i hi] using path.symm

abbrev LayoutOf (word : List Move) := binary (ofWord word)
abbrev marking (word : List Move) := marks (ofWord word)

def rimStart (word : List Move) : Exposed (LayoutOf word) :=
  let p := ofWord word
  ⟨side p .left trivial 1,by simp [side,binary,isGlued,owner,Layout.size]⟩

theorem rim_orbit (word : List Move) (x : Exposed (LayoutOf word)) :
    Orbit (sewn (LayoutOf word)).faceStep
      (.rim x,.forward) (.rim (rimStart word),.forward) := by
  generalize eq : rimStart word = r
  have path := single_exterior_rim (ofWord word) x r
  clear eq
  induction path with
  | start => exact .refl _
  | next _ previous => exact .trans previous (.edge _)
  | @prev y _ previous =>
    have hop := Orbit.edge (f := (sewn (LayoutOf word)).faceStep)
      (Disk.Dart.rim ((LayoutOf word).rimPrev y),Port.forward)
    change Orbit _ _ (Disk.Dart.rim ((LayoutOf word).rimNext ((LayoutOf word).rimPrev y)), _) at hop
    rw [rimNext_prev] at hop
    exact .trans previous hop.symm

private theorem corner_representative (c : Disk.Cells I) (d : Disk.Dart c) :
    ∃ x : Exposed c, Orbit (sewn c).faceStep (d,.across) (.rim x,.across) := by
  obtain ⟨k,_,x,eq⟩ := every_corner_meets_rim c d
  have travel := orbit_iter (sewn c).faceStep (2*k) (d,.across)
  rw [(corner_walk (sewn c) k d).1,eq] at travel
  exact ⟨x,travel⟩

/-- A slot on a bounded face has even perimeter at least six. An arbitrary
slot is either on the exterior face or has such a first return. -/
theorem every_web_face (word : List Move)
    (z : Slot (weight (LayoutOf word) (marking word))) :
    let c := LayoutOf word
    let M := marking word
    let walk := boundaryStep c M
    Orbit walk z (first _ (positive c M) (.rim (rimStart word),.forward)) ∨
      ∃ k, Period walk z (2*k+6) := by
  let c := LayoutOf word
  let M := marking word
  let f := (sewn c).faceStep
  let w := weight c M
  let step' := boundaryStep c M
  have inj : ∀ a b, step' a=step' b → a=b := step_injective f (core_injective c) w (positive c M)
  have start := orbit_stage f w (positive c M) z
  have corner (d : Disk.Dart c) (p : Orbit f z.old (d,.across)) : ∃ k, Period step' z (2*k+6) := by
    obtain ⟨x,px⟩ := corner_representative c d
    have full := start.trans (orbit_expand f w (positive c M) (p.trans px))
    obtain h | h := binary_marked_corner word x
    · exact ⟨0,(period_in_orbit step' inj 6 full).mpr h⟩
    · exact ⟨1,(period_in_orbit step' inj 8 full).mpr h⟩
  cases he : z.old with
  | mk d direction =>
    cases direction with
    | across => exact Or.inr (corner d (by rw [he]; exact .refl _))
    | backward =>
      apply Or.inr (corner ((sewn c).prev d) _)
      rw [he]
      exact .edge _
    | forward =>
      cases d with
      | rim x =>
        apply Or.inl (start.trans (orbit_expand f w (positive c M) _))
        rw [he]
        exact rim_orbit word x
      | inside i =>
        obtain ⟨h, k, eq⟩ := binary_marked_cell word i
        apply Or.inr
        refine ⟨k,(period_in_orbit step' inj _ start).mpr ?_⟩
        rw [he,←eq]
        exact h

end MuThree.BinaryGeometry.WebFaces
