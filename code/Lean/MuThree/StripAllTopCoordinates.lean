import MuThree.StripAllTopCircuit

/-! Compare each degree of every standard coordinate of the four actual
signed spider circuits to the independently assembled pigment contractions.
The free boundary is grouped in wire-ID order just for the comparison.
The circuit itself retains clockwise order. -/
namespace MuThree.StripMass.Circuits
open WebMu WebMu.Revised WebMu.Revised.Bar MuThree.StripMass.Norm

def triple (n : Nat) := [n/9,(n/3)%3,n%3]

def seamInput (d : Diagram) (i : Nat) : WebMu.Word :=
  if d.input.isEmpty then [] else (triple i).reverse.map (2-·)

def codeAt (read : Nat → Nat) (indices : List Nat) := indices.foldl (fun a v => 3*a+read v) 0

def setDegree (out : Entries) (b i j : Nat) (e a : Int) : Entries :=
  let h := out.getD b ∅
  let k := (i,j,e)
  out.insert b (h.insert k (h.getD k 0+a))

def fromCircuit (d : Diagram) (isMatching : Bool) : Entries :=
  let f : Option (Circuit d.input d.output) := if isMatching then none else some (web d)
  let inputSize := if d.input.isEmpty || isMatching then 1 else 27
  let signs := if isMatching then freeSigns d else d.output
  let wires := if isMatching then d.outputWires.filter (· ∈ d.free) else d.outputWires
  (List.range inputSize).foldl (fun out i =>
    let coords := match f with
      | some circuit => evalSparse circuit (seamInput d i)
      | none => evalSparse (matching d) []
    coords.fold (fun out w l =>
      let read := fun v =>
        let p := wires.idxOf v
        label (!signs[p]!) w[p]!
      let external := codeAt read d.free
      let j := if isMatching then 0 else codeAt read d.eastBottom
      l.foldl (fun out (e,a) =>
        let normalized := -e+(if d.input.isEmpty || isMatching then 0 else potential i) -
          (if d.eastBottom.isEmpty || isMatching then 0 else potential j)
        setDegree out external i j normalized a) out) out) ∅

def grouped (a : Entries) :=
  (a.toList.map (fun (z,h) => (z,ordered h))).mergeSort (fun x y => x.1≤y.1)

inductive Frag where
  | one | left | cell | right
  deriving DecidableEq, Repr

def diagram : Frag → Diagram
  | .one => oneData | .left => leftData | .cell => cellData | .right => rightData
def fragment : Frag → Piece
  | .one => single | .left => leftCap | .cell => middleCell | .right => rightCap
def cups : Frag → List Matching.Cup
  | .one => Matching.singleCups | .left => Matching.leftCups
  | .cell => Matching.middleCups | .right => Matching.rightCups

set_option maxRecDepth 60000
set_option maxHeartbeats 0

/-- Actual standard-coordinate Fourier coefficients from the typed circuits:
all input triples, output words, and Laurent degrees simultaneously. -/
theorem spider_local_coordinates (f : Frag) :
    grouped (fromCircuit (diagram f) false)=grouped (byBoundary (fragment f)) := by
  cases f <;> native_decide

def cupAssignments : List Matching.Cup → List (List (Nat × Nat) × Int)
  | [] => [([],0)]
  | (a,b,s)::ps => (cupAssignments ps).flatMap (fun (state,d) =>
    [0,1,2].map (fun c => ((a,c)::(b,c)::state,d+(label s c:Int))))

def matchingCoordinates (f : Frag) : Entries :=
  (cupAssignments (cups f)).foldl (fun out (w,e) =>
    let read := fun wire => (w.lookup wire).getD 0
    setDegree out (codeAt read (diagram f).free) 0 0 e 1) ∅

theorem spider_matching_coordinates (f : Frag) :
    grouped (fromCircuit (diagram f) true)=grouped (matchingCoordinates f) := by
  cases f <;> native_decide

end MuThree.StripMass.Circuits
