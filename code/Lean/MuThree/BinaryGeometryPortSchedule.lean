import MuThree.BinaryGeometryDoubleLinks

/-! Named seam labels on the actual material rails. The two banks of each
rail are distinguished before reflection, making eight distinct doubled
ports at each cut. Check the equality of every successive pair of port
lists along the complete word. -/
namespace MuThree.BinaryGeometry.PortSchedule
open BinaryRail MuThree.BinaryGeometry.Cells MuThree.BinaryGeometry.Schedule MuThree.BinaryGeometry.Traversal
open MuThree.BinaryGeometry.Web MuThree.BinaryGeometry.Incidence MuThree.BinaryGeometry.FragmentGraphs
open MuThree.BinaryGeometry.FragmentStars

/-- A cut dart is the branch of the rail hub on the later side of the cut. -/
abbrev Attachment := Bool × Name × Bool × Port
def anchor (r : Cursor) (sheet upper bank : Bool) : Attachment :=
  (sheet,if upper then .free (.top r.1 r.2) else .free (.bottom r.1 false),bank,if bank then .forward else .backward)
def sectionPorts (r : Cursor) (u : Fin 8) : Attachment :=
  let sheet := decide (4≤u.val)
  let s := if sheet then 7-u.val else u.val
  anchor r sheet (2≤s) (s%2=1)

private theorem eight (i : Fin 8) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by revert i; decide

private def shape (a : Attachment) : Bool × Bool × Bool :=
  (a.1,match a.2.1 with | .free (.top ..) => true | _ => false,a.2.2.1)

private theorem port_shape (r : Cursor) (i : Fin 8) :
    shape (sectionPorts r i)=shape (sectionPorts (0,0) i) := by
  rcases eight i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem eight_different (r : Cursor) (a b : Fin 8) (eq : sectionPorts r a=sectionPorts r b) : a=b := by
  have finiteTest : ∀ i j : Fin 8, shape (sectionPorts (0,0) i)=shape (sectionPorts (0,0) j) → i=j := by decide
  exact finiteTest _ _ ((port_shape r a).symm.trans ((congrArg shape eq).trans (port_shape r b)))

def seam (p : Layout) (q : Piece) (east : Bool) (u : Fin 8) : Attachment :=
  let sheet := decide (4≤u.val)
  let s := if sheet then 7-u.val else u.val
  let e := (if east then 2 else 0) + (if 2≤s then 0 else 1)
  let b := decide (s%2=1)
  (sheet,rename p q e,b,if b then .forward else .backward)

theorem starts (p : Layout) : seam p .left true=sectionPorts (0,0) := by
  funext i; rcases eight i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem ends (p : Layout) :
    seam p .right false=sectionPorts (p.gaps-1,p.height (p.gaps-1)) := by
  funext i; rcases eight i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem before_letter (p : Layout) (t : Tag) : seam p (.move t) false=sectionPorts (source p t) := by
  cases t <;> funext i <;> rcases eight i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem after_letter (p : Layout) (t : Tag) : seam p (.move t) true=sectionPorts (target t) := by
  cases t <;> funext i <;> rcases eight i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

def Compatible (p : Layout) (q t : Piece) := seam p q true=seam p t false

def ordered (p : Layout) (last : Piece) : List Piece → Prop
  | [] => True
  | q::qs => Compatible p last q ∧ ordered p q qs

private theorem append_end (p : Layout) (prev : Piece) (xs : List Piece) (q n : Piece)
    (h : ordered p prev (xs++[q])) (edge : Compatible p q n) : ordered p prev (xs++[q,n]) := by
  induction xs generalizing prev with
  | nil => exact ⟨h.1,edge,trivial⟩
  | cons x xs ih => exact ⟨h.1,ih x h.2⟩

private theorem trace_walk {p : Layout} {a z : Cursor} {steps : List Tag} (w : Walk p a steps z)
    (last next : Piece) (before : seam p last true=sectionPorts a) (after : seam p next false=sectionPorts z) :
    ordered p last (steps.reverse.map Piece.move ++ [next]) := by
  induction w generalizing next with
  | nil => exact ⟨before.trans after.symm,trivial⟩
  | step t _ ih =>
    have cont := ih (.move t) (before_letter p t)
    have adj : Compatible p (.move t) next := (after_letter p t).trans after.symm
    simpa only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append] using
      append_end p last _ (.move t) next cont adj

theorem complete_seam_schedule (word : List Move) :
    ordered (ofWord word) .left ((phases word).map Piece.move ++ [.right]) := by
  have w := trace_walk (walk_word word) .left .right (starts _) (ends _)
  simpa [backwards] using w

end MuThree.BinaryGeometry.PortSchedule
