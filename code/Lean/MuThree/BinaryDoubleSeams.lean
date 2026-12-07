import MuThree.BinaryDoubleLocal

/-! Adjacent cuts receive the identical named physical strand at each
of the eight ordered ports. The equality is valid through empty runs,
both end caps and arbitrary strings of consecutive ears. -/
namespace MuThree.BinaryGeometry.DoubleSeams
open BinaryRail Cells Schedule Traversal FragmentStars FragmentGraphs DoubleWires DoubleSlots DoubleAtlas

def pieces (w : List Move) : List Piece := [.left]++(phases w).map Piece.move++[.right]

theorem mem_pieces (w : List Move) (q : Piece) : q∈pieces w ↔ admissible (ofWord w) q := by
  cases q with
  | left | right => simp [pieces,admissible]
  | move t => simp [pieces,admissible,phase_iff]

theorem distinct_pieces (w : List Move) : (pieces w).Nodup := by
  have mid : ((phases w).map Piece.move).Nodup := List.pairwise_map.mpr
    ((tags_nodup 0 (heights w)).imp (fun h e=>h (Piece.move.inj e)))
  apply List.nodup_append.mpr
  refine ⟨?_,by simp,?_⟩
  · apply List.nodup_append.mpr
    exact ⟨by simp,mid,by simp⟩
  · simp

def stepsAgree (p : Layout) : (prev : Piece)→List Piece→Prop
  | _,[] => True
  | prev,q::qs => DoubleWires.outgoing prev=incoming p q ∧ stepsAgree p q qs

theorem steps_join (p : Layout) (a : Piece) (xs ys : List Piece) :
    stepsAgree p a (xs++ys) ↔ stepsAgree p a xs ∧ stepsAgree p ((xs.getLast?).getD a) ys := by
  induction xs generalizing a with
  | nil => simp [stepsAgree]
  | cons x xs ih =>
    rw [List.cons_append,stepsAgree,ih,stepsAgree]
    cases xs with
    | nil => simp [and_assoc]
    | cons y ys => simp [List.getLast?_cons, and_assoc]

theorem walk_parts (p : Layout) (ts : List Tag) (c : Cursor) (w : Walk p (0,0) ts c) :
    stepsAgree p .left (ts.reverse.map Piece.move) ∧
    DoubleWires.outgoing (((ts.reverse.map Piece.move).getLast?).getD .left)=c := by
  induction w with
  | nil => exact ⟨trivial,rfl⟩
  | step t w ih =>
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil]
    rw [steps_join]
    exact ⟨⟨ih.1,ih.2,trivial⟩,by simp [DoubleWires.outgoing]⟩

theorem sewn_schedule (w : List Move) :
    stepsAgree (ofWord w) .left ((phases w).map Piece.move++[.right]) := by
  have h := walk_parts (ofWord w) _ _ (walk_word w)
  simp only [backwards,List.reverse_reverse] at h
  rw [steps_join]
  exact ⟨h.1,h.2,trivial⟩

def west : Kind→Nat | .left => 0 | _ => 8
def east : Kind→Nat | .right => 0 | _ => 8

def decodePort (i : Nat) := (decide (4≤i),if i<4 then i else 7-i)

set_option maxRecDepth 5000 in
theorem ports_fixed (q : Kind) :
    (∀ i : Fin (west q), atIndex q i=((decodePort i).1,.port false (decodePort i).2)) ∧
    (∀ i : Fin (east q), atIndex q (west q+i)=((decodePort i).1,.port true (decodePort i).2)) ∧
    west q+east q=boundary q := by cases q <;> native_decide

theorem matching_ports (p : Layout) (q r : Piece) (hs : DoubleWires.outgoing q=incoming p r)
    (i : Nat) (v : i<east (kind q)) (u : i<west (kind r)) :
    label p q (atIndex (kind q) (west (kind q)+i))=label p r (atIndex (kind r) i) := by
  have right := (ports_fixed (kind q)).2.1 ⟨i,v⟩
  have left := (ports_fixed (kind r)).1 ⟨i,u⟩
  change atIndex (kind q) (west (kind q)+i)=_ at right
  change atIndex (kind r) i=_ at left
  rw [right,left]
  simp [label,DoubleWires.read,hs]

end MuThree.BinaryGeometry.DoubleSeams
