import MuThree.StripAllTopCoordinates
import MuThree.StripFork

/-! Pointwise signed-coordinate formulas for the clockwise cut chart, with
the exterior represented in the fixed free-wire order of the pigment sum.
The finite certificate tests every exterior word, including those absent
from both sparse maps. -/
namespace MuThree.StripMass.Circuits
open WebMu WebMu.Laurent WebMu.Revised WebMu.Revised.Bar MuThree.StripMass.Norm
open MuThree.StripMass.LocalMoments MuThree.StripMoments

def freeWord (d : Diagram) (z : Nat) : WebMu.Word :=
  let pigments := decodeWord d.free.length z
  ((d.outputWires.zip d.output).filter (fun (v,_) => v∈d.free)).map
    (fun (v,s) => label (!s) pigments[d.free.idxOf v]!)

def eastWord (d : Diagram) (j : Nat) : WebMu.Word :=
  if d.eastBottom.isEmpty then [] else (triple j).reverse.map (2-·)

def chartWord (d : Diagram) (z j : Nat) : WebMu.Word :=
  let w := freeWord d z
  w.take d.topWidth ++ (eastWord d j ++ w.drop d.topWidth)

def coordGain (d : Diagram) (i j : Nat) : Int :=
  (if d.input.isEmpty then 0 else potential i)-(if d.eastBottom.isEmpty then 0 else potential j)

def jetAt (p : Laurent) (height : Int) : Jet :=
  ⟨coeff p height,coeff p (height-1),coeff p (height-2)⟩

def inputSize (d : Diagram) := if d.input.isEmpty then 1 else 27
def outputSize (d : Diagram) := if d.eastBottom.isEmpty then 1 else 27

def allCutsCheck (f : Frag) : Bool :=
  let d:=diagram f
  let h:=byBoundary (fragment f)
  (List.range (inputSize d)).all (fun i =>
    let m:=evalSparse (web d) (seamInput d i)
    (List.range (3^d.free.length)).all (fun z =>
      let group:=h.getD z ∅
      let w:=freeWord d z
      let u:=w.take d.topWidth
      let v:=w.drop d.topWidth
      (List.range (outputSize d)).all (fun j =>
        let cap:=coordGain d i j
        let p:=m.getD (u++(eastWord d j++v)) []
        p.all (fun t => decide (t.1≤cap)) && decide (jetAt p cap=read group i j))))

def allCupCheck (f : Frag) : Bool :=
  let d:=diagram f
  let h:=matchingCoordinates f
  let m:=evalSparse (matching d) []
  (List.range (3^d.free.length)).all (fun z =>
    let p:=m.getD (freeWord d z) []
    p.all (fun t => decide (t.1≤0)) && decide (jetAt p 0=read (h.getD z ∅) 0 0))

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem all_physical_cuts (f : Frag) : allCutsCheck f=true ∧ allCupCheck f=true := by
  cases f <;> native_decide

theorem clockwise_jet (f : Frag) (i z j : Nat) (hi : i<inputSize (diagram f))
    (hz : z<3^(diagram f).free.length) (hj : j<outputSize (diagram f)) :
    let d:=diagram f
    let p:=(evalSparse (web d) (seamInput d i)).getD (chartWord d z j) []
    (∀ t∈p,t.1≤coordGain d i j) ∧
    jetAt p (coordGain d i j)=read ((byBoundary (fragment f)).getD z ∅) i j := by
  have h := (all_physical_cuts f).1
  have h₁ := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  have h₂ := List.all_eq_true.mp h₁ z (List.mem_range.mpr hz)
  have h₃ := List.all_eq_true.mp h₂ j (List.mem_range.mpr hj)
  simpa [chartWord,List.all_eq_true] using h₃

theorem clockwise_cup_jet (f : Frag) (z : Nat) (hz : z<3^(diagram f).free.length) :
    let d:=diagram f
    let p:=(evalSparse (matching d) []).getD (freeWord d z) []
    (∀ t∈p,t.1≤0) ∧ jetAt p 0=read ((matchingCoordinates f).getD z ∅) 0 0 := by
  have h := List.all_eq_true.mp (all_physical_cuts f).2 z (List.mem_range.mpr hz)
  simpa [List.all_eq_true] using h

end MuThree.StripMass.Circuits
