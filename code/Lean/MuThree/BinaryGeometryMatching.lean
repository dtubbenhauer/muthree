import MuThree.BinaryGeometrySelected

/-! ## Gray ends and the reduced matching (Lemma 3G.2)

The only surviving edges after the selected boundaries are erased are
pendant legs at marked rim links. The two legs created at a marked corner
are identified as the two gray ends of that same selected face. This gives
one matching arc at that corner, uniformly in the word.
-/

namespace MuThree.BinaryGeometry.Matching
open MuThree.BinaryGeometry.Web MuThree.BinaryGeometry.Disk MuThree.BinaryGeometry.Cells
open MuThree.BinaryGeometry.Expansion MuThree.BinaryGeometry.Marked MuThree.BinaryGeometry.Selected

abbrev MarkedCorner (p : Layout) := {x : Exposed (binary p) // marks p x = true}

inductive End where | left | right
  deriving DecidableEq

abbrev Leg (p : Layout) := MarkedCorner p × End

def other (e : End) : End := match e with | .left => .right | .right => .left

def matching (z : Leg p) : Leg p := (z.1, other z.2)

theorem matching_involution (z : Leg p) : matching (matching z) = z ∧ matching z ≠ z := by
  obtain ⟨x,e⟩ := z
  cases e <;> simp [matching,other]

/-- The two directed appearances of the same unoriented local edge. -/
def onRoute (e : Point × Point) : Bool :=
  decide (e ∈ insideRoute ∨ (e.2,e.1) ∈ insideRoute)

def legName : Point × Point → Option End
  | (.x,.legX) | (.legX,.x) => some .left
  | (.y,.legY) | (.legY,.y) => some .right
  | _ => none

theorem surviving_local_edges (e : Point × Point) (he : e ∈ outsideRoute) :
    onRoute e = false ↔ ∃ l, legName e = some l := by
  obtain ⟨u,v⟩ := e
  cases u <;> cases v <;> simp_all [outsideRoute,insideRoute,onRoute,legName]

/-- Both internal segments and branch points of one marked link have its
corner as their geometric key. The two distinct leg endpoints keep that
same key when a selected face is erased. -/
inductive MaterialEdge (p : Layout) where
  | across (d : Disk.Dart (binary p))
  | cellLink (i : Side p)
  | unmarkedRim (x : Exposed (binary p)) (unmarked : marks p x=false)
  | markedRim (x : MarkedCorner p) (arc : Point × Point) (onWalk : arc ∈ outsideRoute)

/-- Original across-edges have selected faces on both sides. Inside cell
links and the core segments of a rim link have a selected boundary on one
side. A selected segment has to occur on the three-edge inside route,
in one of its two orientations. -/
def erased : MaterialEdge p → Prop
  | .across d => ∃ x y, label p (d,.across)=.selected x ∧
      label p ((sewn _).partner (d,.across))=.selected y
  | .cellLink i => ∃ x, label p ((sewn _).partner (.inside i,.forward))=.selected x
  | .unmarkedRim x _ => ∃ y, label p ((sewn _).partner (.rim x,.forward))=.selected y
  | .markedRim _ arc _ => onRoute arc = true

def boundaryLeg : MaterialEdge p → Option (Leg p)
  | .markedRim x arc _ => (legName arc).map (x,·)
  | _ => none

theorem surviving_iff_leg (e : MaterialEdge p) : ¬erased e ↔ ∃ l, boundaryLeg e=some l := by
  cases e with
  | across d =>
    obtain ⟨ha,hb⟩ := across_endpoints p d
    have h : erased (MaterialEdge.across (p:=p) d) := ⟨_,_,ha,hb⟩
    simp [h,boundaryLeg]
  | cellLink i =>
    have h : erased (.cellLink (p:=p) i) := ⟨_,rfl⟩
    simp [h,boundaryLeg]
  | unmarkedRim x hx =>
    have h : erased (.unmarkedRim (p:=p) x hx) := ⟨_,rfl⟩
    simp [h,boundaryLeg]
  | markedRim x arc h =>
    simp [erased,boundaryLeg,←surviving_local_edges arc h]

theorem both_gray_ends_realized (x : MarkedCorner p) (l : End) :
    ∃ e : MaterialEdge p, boundaryLeg e=some (x,l) ∧ ¬erased e := by
  cases l with
  | left =>
    let e : MaterialEdge p := .markedRim x (.x,.legX) (by simp [outsideRoute])
    exact ⟨e,rfl,(surviving_iff_leg e).mpr ⟨_,rfl⟩⟩
  | right =>
    let e : MaterialEdge p := .markedRim x (.y,.legY) (by simp [outsideRoute])
    exact ⟨e,rfl,(surviving_iff_leg e).mpr ⟨_,rfl⟩⟩

/-- At a selected face the two distinct surviving gray ends force each
other as partners; each surviving boundary leg occurs at exactly this
indexed corner. -/
theorem forced_reduced_matching (l k : Leg p) :
    l.1 = k.1 ∧ l ≠ k ↔ k = matching l := by
  obtain ⟨a,ea⟩ := l
  obtain ⟨b,eb⟩ := k
  cases ea <;> cases eb <;> simp [matching,other] <;> grind

end MuThree.BinaryGeometry.Matching
