import MuThree.StripMassPieces

/-! All-top single-web transfer of Appendix C. Enumerate all proper pigment
assignments of each actual fragment, use the local split, merge and cup
weights, undo bending and change the gauge on each seam. -/
namespace MuThree.StripMass

abbrev Hist := Std.HashMap (Nat × Nat × Int) Int
/-- Deterministic lexicographic row order when two independently constructed
hash tables of diagram coordinates are compared extensionally. -/
def ordered (h : Hist) :=
  h.toList.mergeSort (fun x y =>
    x.1.1 < y.1.1 || (x.1.1 == y.1.1 &&
      (x.1.2.1 < y.1.2.1 || (x.1.2.1 == y.1.2.1 && x.1.2.2 ≤ y.1.2.2))))

def label (negative : Bool) (a : Nat) := if negative then 2-a else a

def assignments : List (Nat × Nat × Nat) :=
  [(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]
def matchPigment (written candidate : Nat) := written==3 || written==candidate

def indexCut (w : Array Nat) (cut : List Nat) :=
  cut.foldl (fun k i => 3*k+w[i]!) 0

/-- Evaluate the Laurent exponent for a fully colored fragment. -/
def finishedDegree (p : Piece) (w : Array Nat) (d : Int) : Int :=
  let cups := (p.cups.map fun (e,s) => (label s w[e]! : Int)).sum
  let unbend := ((p.west.zip p.unbend).map fun (e,s) => (label s w[e]! : Int)).sum
  d+cups-unbend

/-- Enumerate all six local bijections of the three pigments at each vertex,
enforcing equality of every previously colored wire. The callback chooses
whether to retain the free boundary word as well as the seam colors. -/
def enumerate {α : Type} (p : Piece) (finish : Array Nat → Int → α → α)
    (vs : List Vertex) (w : Array Nat) (d : Int) (out : α) : α :=
  match vs with
  | [] => finish w (finishedDegree p w d) out
  | v::tail => assignments.foldl (fun acc (a,b,c) =>
    if matchPigment w[v.left]! a && matchPigment w[v.right]! b && matchPigment w[v.third]! c then
      let x := label v.negative a
      let y := label v.negative b
      let shift : Int := if v.split then (if x>y then 1 else 0) else (if x<y then -1 else 0)
      enumerate p finish tail (((w.set! v.left a).set! v.right b).set! v.third c) (d+shift) acc
    else acc) out

def transfer (p : Piece) : Hist := enumerate p (fun w d out =>
    let k := (indexCut w p.west,indexCut w p.east,d)
    out.insert k (out.getD k 0+1)) p.vertices (Array.replicate p.wires 3) 0 ∅

abbrev State := Fin 27
abbrev Vec := State → Int
abbrev Matrix := State → State → Int

def potential (i : Nat) : Int :=
  (#[2,2,2,1,1,1,2,2,3,1,1,1,0,0,1,1,1,2,1,1,2,1,1,1,2,2,3] : Array Int)[i]!

def leftHistogram := transfer leftCap
def midHistogram := transfer middleCell
def rightHistogram := transfer rightCap
def singleHistogram := transfer single

def left (d : Int) : Vec := fun i => leftHistogram.getD (0,i.val,d+potential i) 0
def middle (d : Int) : Matrix := fun i j => midHistogram.getD (i.val,j.val,d+potential j-potential i) 0
def right (d : Int) : Vec := fun i => rightHistogram.getD (i.val,0,d-potential i) 0

def dot (x y : Vec) := ((List.finRange 27).map (fun i => x i * y i)).sum
def act (c : Matrix) (x : Vec) : Vec := fun i => dot (c i) x
def add (x y : Vec) : Vec := fun i => x i + y i
def sub (x y : Vec) : Vec := fun i => x i - y i
def scale (t : Int) (x : Vec) : Vec := fun i => t*x i

def g := add (sub (act (middle 0) (right 1)) (right 1)) (act (middle 1) (right 0))
def h := sub (act (middle 0) g) g

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem single_cell_coefficients :
    singleHistogram.getD (0,0,0) 0 = 2 ∧ singleHistogram.getD (0,0,1) 0 = 66 := by native_decide

theorem gauge_polynomial :
    leftHistogram.toList.all (fun ((_,i,d),_) => d ≥ potential i) = true ∧
    midHistogram.toList.all (fun ((i,j,d),_) => d+potential i ≥ potential j) = true ∧
    rightHistogram.toList.all (fun ((i,_,d),_) => d+potential i ≥ 0) = true := by native_decide

theorem local_identities :
    (∀ i : State, act (middle 0) (right 0) i = right 0 i) ∧
    dot (left 0) (right 0) = 2 ∧ dot (left 1) (right 0)+dot (left 0) (right 1)=185 ∧
    (∀ i : State, act (middle 0) h i = 3*h i) ∧ dot (left 0) g=347 ∧ dot (left 0) h=676 := by
  native_decide

end MuThree.StripMass
