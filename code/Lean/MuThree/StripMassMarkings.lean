import MuThree.StripMassMatching

/-! Appendix CA.1 for arbitrary sequences of marked joins by independent
two-layer pigment contractions. Each of the three seams has a pigment in
each layer. All six colors are retained; no web-basis coefficient table enters.
The second mark in a two-join sample lies outside the chosen fragment: the
source graph extraction returns identical vertex, cup and port lists for
TT/TB and BT/BB. The two left caps likewise have identical incidence lists. -/
namespace MuThree.StripMass.Markings
open MuThree.StripMass MuThree.StripMass.Norm

inductive Mark where
  | top | bottom
  deriving DecidableEq, Repr

abbrev ZeroColumn := Fin 729 → Int

def cell : Mark → Piece
  | .top => middleCell
  | .bottom => middleBT

def cap : Mark → Piece
  | .top => rightCap
  | .bottom => rightBottom

def bottomRows := rowsOf (product middleBT)
def bottomRight := product rightBottom

def advance (m : Mark) (x : ZeroColumn) : ZeroColumn := fun i =>
  applyRows (match m with | .top => matrixRows | .bottom => bottomRows) (fun (j,_) => x j) (i,0)

def terminal (m : Mark) : ZeroColumn := fun i =>
  (match m with | .top => Norm.rightH | .bottom => bottomRight).getD (i.val,0,0) 0

def leftCount (v : ZeroColumn) := closeWith Norm.leftH 0 (fun (i,_) => v i)
def leading : ZeroColumn := fun i => if i.val=140 ∨ i.val=336 ∨ i.val=364 then 1 else 0

/-- All terms, not just degree-zero entries, are checked for this gauge bound
on bottom-marked pieces. Top-marked pieces are checked in gauge_polynomial. -/
theorem gauge_bottom :
    (transfer middleBT).toList.all (fun ((i,j,d),_) => d+potential i ≥ potential j) = true ∧
    (transfer rightBottom).toList.all (fun ((i,_,d),_) => d+potential i ≥ 0) = true := by native_decide

theorem local_mark (m : Mark) :
    (∀ i : Fin 729, advance m leading i=leading i) ∧
    (∀ i : Fin 729, terminal m i=leading i) := by
  cases m <;> native_decide

theorem left_count : leftCount leading=2 := by native_decide

def suffix (last : Mark) : List Mark → ZeroColumn
  | [] => terminal last
  | m::ms => advance m (suffix last ms)

theorem same_suffix (last : Mark) (ms : List Mark) : suffix last ms = leading := by
  induction ms with
  | nil => exact funext (local_mark last).2
  | cons m ms ih => rw [suffix,ih]; exact funext (local_mark m).1

/-- n≥2 flowers, with any choices at the n−1 joins. The single flower is
covered independently by Norm.single_norm. Nonnegative gauged powers give
the vanishing below the displayed (unnormalized top) grading. -/
theorem all_markings_double_leading (last : Mark) (ms : List Mark) :
    leftCount (suffix last ms)=2 := by rw [same_suffix,left_count]

end MuThree.StripMass.Markings
