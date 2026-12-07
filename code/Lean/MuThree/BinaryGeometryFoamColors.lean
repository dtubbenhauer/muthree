import MuThree.BinaryGeometryPrismEvaluation
import MuThree.FoamTrace

/-! The three pigments on the actual branched web and its matching.
An across edge and every boundary leg carry ζ. The other two pigments
belong to the adjacent selected corners. Subdivision at a marked corner
changes the pigment only on the short middle arc. The two continuations at
every red unzip preserve their colors, and the contact's third pigment is
forced by the colors of its two strands. -/
namespace MuThree.BinaryGeometry.FoamColors
open BinaryRail MuThree.BinaryGeometry.Cells MuThree.BinaryGeometry.Web MuThree.BinaryGeometry.Disk
open MuThree.BinaryGeometry.Numbering MuThree.BinaryGeometry.PolygonPigment MuThree.BinaryGeometry.Matching
open MuThree.BinaryGeometry.MixedClosure MuThree.BinaryGeometry.Selected MuThree.BinaryGeometry.WebFaces
open MuThree.Pigments

def primary : Bool → Root | false => .zero | true => .one

def corePigment (p : Layout) (h : CoreFlag p) : Root :=
  match h.2 with
  | .across => .zeta
  | .backward => primary (hubColor p h.1)
  | .forward => primary (hubColor p ((sewn _).reverse h.1))

def longBit (p : Layout) (x : Exposed (binary p)) := hubColor p (.inside x.val)

def pigment (p : Layout) : MixedFlag p → Root
  | .core s => corePigment p s
  | .inserted l .exterior => primary (longBit p l.1.val)
  | .inserted l .middle => primary (!(longBit p l.1.val))
  | .inserted _ .pendant => .zeta

private theorem primary_ne (a b : Bool) (h : a≠b) : primary a≠primary b := by cases a <;> cases b <;> simp_all [primary]
private theorem primary_zeta (a : Bool) : primary a≠.zeta := by cases a <;> decide

/-- The opposite half-edges of every original core edge have the same pigment. -/
theorem opposite_core (p : Layout) (h : CoreFlag p) : corePigment p ((sewn _).partner h)=corePigment p h := by
  obtain ⟨d,k⟩ := h
  cases k with
  | across => rfl
  | forward => change primary (cornerColor p ((sewn _).tail ((sewn _).next d)))= _; rw [(sewn _).endpoint]; rfl
  | backward =>
    change primary (cornerColor p ((sewn _).tail ((sewn _).reverse ((sewn _).prev d))))= _
    rw [←(sewn _).endpoint,(sewn _).next_prev]; rfl

theorem outer_color (p : Layout) (l : Leg p) : corePigment p (outerPort p l)=primary (longBit p l.1.val) := by
  obtain ⟨x,k⟩ := l
  cases k with
  | right => rfl
  | left =>
    have h := opposite_core p (outerPort p (x,.right))
    rw [opposite_ports] at h
    exact h

/-- Equality on every physical edge, including the closed matching. -/
theorem consistent (p : Layout) (h : MixedFlag p) : pigment p (closedPartner p matching h)=pigment p h := by
  cases h with
  | core s =>
    cases eq : cornerAt p s with
    | none => exact (by simpa [closedPartner,eq,pigment] using opposite_core p s)
    | some l =>
      simp only [closedPartner,eq,pigment]
      rw [←recover_outer p s l eq,outer_color]
  | inserted l b => cases b with | exterior => exact outer_color p l | middle | pendant => rfl

theorem core_distinct (p : Layout) (d : Disk.Dart (binary p)) (a b : Port) (diff : a≠b) :
    pigment p (.core (d,a))≠pigment p (.core (d,b)) := by
  have h := web_colors p (d,.across)
  have different : primary (hubColor p d) ≠ primary (hubColor p ((sewn _).reverse d)) := primary_ne _ _ h
  cases a <;> cases b <;> simp_all [pigment,corePigment,primary_zeta,Ne.symm (primary_zeta _),Ne.symm different]

theorem marked_distinct (p : Layout) (l : Leg p) (a b : Branch) (diff : a≠b) :
    pigment p (.inserted l a)≠pigment p (.inserted l b) := by
  cases a <;> cases b <;> cases h : longBit p l.1.val <;> simp_all [pigment,primary]

/-- The four branch ends around a red edge are identified in the two
specific smoothing pairs. The two surviving strands have opposite primary
pigments. Consequently their restored third edge has the unique pigment ζ. -/
theorem red_unzip (p : Layout) (d : Disk.Dart (binary p)) :
    let d' := (sewn (binary p)).reverse d
    corePigment p (d,.forward)=corePigment p (d',.backward) ∧
    corePigment p (d,.backward)=corePigment p (d',.forward) ∧
    corePigment p (d,.forward)≠corePigment p (d,.backward) ∧
    ∀ z : Root, z≠corePigment p (d,.forward) → z≠corePigment p (d,.backward) → z=.zeta := by
  refine ⟨rfl,?_,core_distinct p d .forward .backward (by decide),?_⟩
  · simp [corePigment,(sewn _).reverse_reverse]
  · have ne := web_colors p (d,.across)
    change hubColor p d≠hubColor p ((sewn _).reverse d) at ne
    intro z hz hz'
    cases z <;> cases a : hubColor p d <;> cases b : hubColor p ((sewn _).reverse d) <;> simp_all [corePigment,primary]

/-- The smoothing follows the very same cyclic ordering whose first return
was computed for selected corners: cross the unzipped edge, then follow
the previous side of that polygon cycle. -/
def smoothNext (p : Layout) (d : Disk.Dart (binary p)) :=
  ((sewn (binary p)).partner (((sewn (binary p)).partner (d,.across)).1,.backward)).1

theorem smooth_step (p : Layout) (d : Disk.Dart (binary p)) : smoothNext p d=(sewn _).cornerStep d := rfl

def corner (p : Layout) (d : Disk.Dart (binary p)) := cornerKey _ ((sewn _).tail ((sewn _).reverse d))

theorem corner_smooth (p : Layout) (d : Disk.Dart (binary p)) : corner p (smoothNext p d)=corner p d := by
  change cornerKey _ ((sewn _).tail ((sewn _).reverse ((sewn _).prev ((sewn _).reverse d))))=_
  rw [←(sewn _).endpoint,(sewn _).next_prev]; rfl

theorem smooth_components (p : Layout) (d : Disk.Dart (binary p)) (x : Exposed (binary p)) :
    Orbit (smoothNext p) d (.rim x) ↔ corner p d=x := by
  have invariant (s t : Disk.Dart (binary p)) (o : Orbit (smoothNext p) s t) : corner p s=corner p t := by
    induction o with
    | refl => rfl
    | edge s => exact (corner_smooth p s).symm
    | symm h ih => exact ih.symm
    | trans h k ih jh => exact ih.trans jh
  have idRim (y : Exposed (binary p)) : corner p (.rim y)=y := cornerKey_at _ y
  constructor
  · intro h; exact (invariant _ _ h).trans (idRim x)
  · intro eq
    obtain ⟨k,_,y,found⟩ := every_corner_meets_rim (binary p) d
    have reach := orbit_iter (smoothNext p) k d
    change Orbit _ d (iter (sewn _).cornerStep k d) at reach
    rw [found] at reach
    have same := (invariant _ _ reach).trans (idRim y)
    rwa [←same,eq] at reach

end MuThree.BinaryGeometry.FoamColors
