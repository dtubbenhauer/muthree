import MuThree.BinaryGeometryDigonLaw

/-! The closed core has a constructive spherical ribbon presentation. Start
with oriented polygon prisms and join distinct components by deleting the two
stars and identifying their boundary circles in opposite cyclic order. The
live flags of this presentation are precisely the actual web core. -/
namespace MuThree.BinaryGeometry.Planar
open BinaryRail BinaryRail.Orientations MuThree.BinaryGeometry.Cells MuThree.BinaryGeometry.Disk
open MuThree.BinaryGeometry.PrismFold MuThree.BinaryGeometry.PrismEvaluation MuThree.BinaryGeometry.PrismCut
open MuThree.BinaryGeometry.DigonLaw MuThree.BinaryGeometry.Fitting MuThree.BinaryGeometry.Census
open MuThree.BinaryGeometry.Traversal MuThree.BinaryGeometry.Pieces MuThree.BinaryGeometry.Schedule
open MuThree.BinaryGeometry.Matching MuThree.BinaryGeometry.MixedClosure MuThree.BinaryGeometry.Connected
open MuThree.BinaryGeometry.Web MuThree.BinaryGeometry.PolygonPigment
open MuThree.BinaryGeometry.Numbering MuThree.BinaryGeometry.Incidence

inductive SphereAssembly : {H : Type} → Graph H → Prop where
  | start {I : Type} (c : Disk.Cells I) (r : Roster I c) : SphereAssembly (disjointPrisms c)
  | splice {H : Type} [DecidableEq H] (g : Graph H) (a b : H) (h : Appropriate g a b) :
      SphereAssembly g → SphereAssembly (joinAt g a b)
  | rename {H K : Type} (g : Graph H) (k : Graph K) (e : Relabel k g) :
      SphereAssembly g → SphereAssembly k

theorem planar_core (w : List Move) : SphereAssembly (core (ofWord w)) := by
  let construction : TopRules := {
    Top := fun g _ => SphereAssembly g
    prisms := fun c r => .start c r
    join := fun g a b h _ old => .splice g a b h old }
  exact .rename _ _ (live_core w) (physical_core_monic construction w)

/-- The positions of both new branches at each subdivision are on the
exterior cycle. This identifies the open web as the diagram formed by
growing two boundary legs along each of those rim edges. -/
theorem outer_insertions (p : Layout) (l : Leg p) :
    (∃x : Exposed (binary p), (outerPort p l).1=.rim x) ∧
    (sewn (binary p)).partner (outerPort p l)=outerPort p (matching l) := by
  refine ⟨?_,opposite_ports p l⟩
  rcases l with ⟨x,b⟩
  cases b <;> exact ⟨_,rfl⟩

/-- Explicit bipartition on original trivalent nodes, inserted nodes,
and leaves. The actual half-edge rule verifies every adjacency. -/
def openColor (p : Layout) : Node p → Bool
  | .core d => hubColor p d
  | .branch l => !(hubColor p (outerPort p l).1)
  | .leaf l => hubColor p (outerPort p l).1

theorem bipartite (p : Layout) {a b : Node p} (h : Adjacent p a b) : openColor p a≠openColor p b := by
  cases h with
  | unchanged s _ => exact web_colors p s
  | exterior l => simp [openColor]
  | middle l =>
    have neq := web_colors p (outerPort p l)
    rw [opposite_ports p l] at neq
    simpa [openColor] using neq
  | pendant l => simp [openColor]

@[simp] theorem valid_change {u v : List Move} (e : u=v) (s : Assignment u) :
    (changeWord e s).Valid ↔ s.Valid := by cases e; rfl

theorem valid_encode (w : List Move) (φ : IncidenceOrientation (ofWord w)) :
    (encode w φ).Valid := by
  rw [encode,valid_change]
  refine ⟨(shift_valid _ _).mpr (valid_read _ _ (walk_word w)),pack_bound _⟩

theorem exact_balance (w : List Move) (φ : IncidenceOrientation (ofWord w)) :
    totalOut (encode w φ).stars=totalReq (encode w φ).stars := total_level_zero _ (valid_encode w φ)

end MuThree.BinaryGeometry.Planar
