import MuThree.StripCosets
import MuThree.StripMassFull

/-! The all-top pieces as signed, typed spider circuits. Programs use the
clockwise boundary starting at the specified physical leg, remove the three
nested west bending cups, and glue the three east outputs top to bottom.
A matching program is recorded on exactly the corresponding free ends. -/
namespace MuThree.StripMass.Circuits
open WebMu WebMu.Revised WebMu.Revised.Bar
inductive VertexOp where
  | y | lam | sigma | positiveCup | negativeCup
  deriving Repr, DecidableEq

abbrev Command := Nat × VertexOp
structure Diagram where
  input : Signs
  output : Signs
  program : List Command
  matching : List Command
  westTop : List Nat
  outputWires : List Nat
  free : List Nat
  eastBottom : List Nat
  topWidth : Nat

def oneData : Diagram := ⟨[], [true,true,false,false,true,true,false,false,true,true,false,false],
  [(0, .positiveCup),(1, .positiveCup),(2, .negativeCup),(3, .negativeCup),(4, .positiveCup),(5, .positiveCup),(5, .y),(4, .y),(7, .y),(5, .lam),(3, .lam),(5, .y),(4, .y),(3, .y),(8, .y),(6, .lam),(4, .lam),(2, .lam),(5, .y),(4, .y),(3, .y),(1, .lam),(5, .lam),(3, .lam),(1, .lam),(3, .y),(2, .y),(0, .lam),(2, .lam),(0, .lam)],
  [(0, .positiveCup),(1, .positiveCup),(1, .negativeCup),(1, .positiveCup),(1, .negativeCup),(1, .positiveCup)],
  [], [4,1,0,2,3,5,7,10,11,9,8,6], [0,1,2,3,4,5,6,7,8,9,10,11], [], 12⟩

def leftData : Diagram := ⟨[], [true,true,false,false,true,false,false,false,true,false,false],
  [(0, .positiveCup),(1, .positiveCup),(2, .negativeCup),(3, .positiveCup),(4, .positiveCup),(5, .positiveCup),(5, .y),(4, .y),(3, .y),(8, .y),(6, .lam),(4, .lam),(2, .lam),(5, .y),(4, .y),(3, .y),(1, .lam),(5, .lam),(3, .lam),(1, .lam),(3, .y),(2, .y),(0, .lam),(2, .lam),(0, .lam)],
  [(0, .positiveCup),(1, .positiveCup),(1, .negativeCup),(1, .positiveCup)],
  [], [7,4,3,5,6,2,1,0,10,9,8], [3,4,5,6,7,8,9,10], [0,1,2], 5⟩

def cellData : Diagram := ⟨[false,false,false], [true,false,false,true,false,false,false,true,false],
  [(3, .positiveCup),(4, .negativeCup),(5, .positiveCup),(6, .positiveCup),(7, .positiveCup),(7, .y),(6, .y),(5, .y),(10, .y),(8, .lam),(6, .lam),(4, .lam),(7, .y),(6, .y),(5, .y),(3, .lam),(7, .lam),(5, .lam),(3, .lam),(5, .y),(5, .y),(2, .sigma),(1, .sigma),(0, .sigma)],
  [(0, .positiveCup),(0, .negativeCup),(0, .positiveCup)],
  [2,1,0], [6,7,8,9,5,4,3,11,10], [6,7,8,9,10,11], [3,4,5], 4⟩

def rightData : Diagram := ⟨[false,false,false], [true,false,false,true,true,false,false,true,true,false],
  [(3, .positiveCup),(4, .negativeCup),(5, .negativeCup),(6, .positiveCup),(7, .positiveCup),(7, .y),(6, .y),(9, .y),(7, .lam),(5, .lam),(7, .y),(6, .y),(5, .y),(10, .y),(8, .lam),(6, .lam),(4, .lam),(7, .y),(6, .y),(5, .y),(3, .lam),(7, .lam),(5, .lam),(3, .lam),(5, .y),(5, .y),(2, .sigma),(1, .sigma),(0, .sigma)],
  [(0, .positiveCup),(0, .negativeCup),(0, .positiveCup),(0, .negativeCup),(0, .positiveCup)],
  [2,1,0], [3,4,5,6,7,8,11,12,10,9], [3,4,5,6,7,8,9,10,11,12], [], 10⟩

end MuThree.StripMass.Circuits
