import MuThree.StripPhysicalCoordinates
import MuThree.StripColoredClosure

/-! Bijective physical chart for every ordered local free-boundary word and
for the three interior seam letters. -/
namespace MuThree.StripMass.Circuits
open WebMu WebMu.Revised WebMu.Revised.Algebra WebMu.Revised.Bar
open MuThree.StripMass.ColoredWords

def freeCode (d : Diagram) (w : WebMu.Word) : Nat :=
  let wires:=d.outputWires.filter (·∈d.free)
  let signs:=freeSigns d
  codeAt (fun v => let pos:=wires.idxOf v; label (!signs[pos]!) w[pos]!) d.free

def wordChartCheck (f : Frag) : Bool :=
  let d:=diagram f
  (List.range (3^d.free.length)).all (fun z =>
    let v:=freeWord d z
    let w:=decodeWord d.free.length z
    freeCode d v=z && validWord d.free.length v && freeCode d w<3^d.free.length &&
      freeWord d (freeCode d w)=w)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem chart_checked (f : Frag) : wordChartCheck f=true := by cases f <;> native_decide

end MuThree.StripMass.Circuits
