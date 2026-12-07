import Std

/-! Appendix C, “Counting the degree-one coordinates,” the single-cell tangle. Each trivalent vertex
names the two ordered parallel wires and its third wire, the split/merge
choice and the negative/positive label change. Wire identifiers are local
to a fragment. These incidence and peeling data follow color_transfer.py
(local_piece, graph_weights) applied to the single flower, the two end caps
and the interior cell. No tensor entries are tabulated here. -/
namespace MuThree.StripMass

structure Vertex where
  left : Nat
  right : Nat
  third : Nat
  split : Bool
  negative : Bool
  deriving Repr

structure Piece where
  wires : Nat
  vertices : List Vertex
  cups : List (Nat × Bool)
  west : List Nat
  east : List Nat
  unbend : List Bool
  deriving Repr

def single : Piece := ⟨42,
   [⟨21,19,4,false,true⟩,
    ⟨6,29,21,false,false⟩,
    ⟨19,14,20,true,true⟩,
    ⟨14,12,1,false,true⟩,
    ⟨12,0,13,true,true⟩,
    ⟨32,30,29,false,true⟩,
    ⟨24,22,20,false,true⟩,
    ⟨30,24,31,true,true⟩,
    ⟨17,15,13,false,true⟩,
    ⟨22,17,23,true,true⟩,
    ⟨8,38,32,false,false⟩,
    ⟨15,2,16,true,true⟩,
    ⟨9,39,38,false,true⟩,
    ⟨35,33,31,false,true⟩,
    ⟨39,35,40,true,true⟩,
    ⟨27,25,23,false,true⟩,
    ⟨33,27,34,true,true⟩,
    ⟨16,3,18,true,false⟩,
    ⟨25,18,26,true,true⟩,
    ⟨11,41,40,false,true⟩,
    ⟨37,36,34,false,true⟩,
    ⟨41,37,10,true,true⟩,
    ⟨26,5,28,true,false⟩,
    ⟨36,28,7,true,true⟩],
   [(7,false),(10,false),(11,true),(9,true),(8,false),(6,false)], [], [], []⟩

def leftCap : Piece := ⟨34,
   [⟨20,18,7,false,true⟩,
    ⟨8,26,20,false,false⟩,
    ⟨18,13,19,true,true⟩,
    ⟨13,11,4,false,true⟩,
    ⟨11,3,12,true,true⟩,
    ⟨29,27,26,false,true⟩,
    ⟨23,21,19,false,true⟩,
    ⟨27,23,28,true,true⟩,
    ⟨16,14,12,false,true⟩,
    ⟨21,16,22,true,true⟩,
    ⟨9,32,29,false,false⟩,
    ⟨14,5,15,true,true⟩,
    ⟨10,33,32,false,true⟩,
    ⟨31,30,28,false,true⟩,
    ⟨33,31,0,true,true⟩,
    ⟨25,24,22,false,true⟩,
    ⟨30,25,1,true,true⟩,
    ⟨15,6,17,true,false⟩,
    ⟨24,17,2,true,true⟩],
   [(2,false),(1,false),(0,false),(10,true),(9,false),(8,false)], [], [0,1,2], []⟩

def middleCell : Piece := ⟨30,
   [⟨2,6,12,true,false⟩,
    ⟨12,7,13,true,true⟩,
    ⟨16,14,13,false,true⟩,
    ⟨18,16,19,true,true⟩,
    ⟨20,18,1,false,true⟩,
    ⟨23,20,24,true,true⟩,
    ⟨25,23,0,false,true⟩,
    ⟨10,28,25,false,false⟩,
    ⟨14,8,15,true,true⟩,
    ⟨11,29,28,false,true⟩,
    ⟨27,26,24,false,true⟩,
    ⟨29,27,3,true,true⟩,
    ⟨22,21,19,false,true⟩,
    ⟨26,22,4,true,true⟩,
    ⟨15,9,17,true,false⟩,
    ⟨21,17,5,true,true⟩],
   [(5,false),(4,false),(3,false),(11,true),(10,false)], [0,1,2], [3,4,5], [false,false,false]⟩

def rightCap : Piece := ⟨38,
   [⟨2,3,13,true,false⟩,
    ⟨13,4,14,true,true⟩,
    ⟨17,15,14,false,true⟩,
    ⟨19,17,20,true,true⟩,
    ⟨21,19,1,false,true⟩,
    ⟨26,21,27,true,true⟩,
    ⟨28,26,0,false,true⟩,
    ⟨9,34,28,false,false⟩,
    ⟨15,5,16,true,true⟩,
    ⟨10,35,34,false,true⟩,
    ⟨31,29,27,false,true⟩,
    ⟨35,31,36,true,true⟩,
    ⟨24,22,20,false,true⟩,
    ⟨29,24,30,true,true⟩,
    ⟨16,6,18,true,false⟩,
    ⟨22,18,23,true,true⟩,
    ⟨12,37,36,false,true⟩,
    ⟨33,32,30,false,true⟩,
    ⟨37,33,11,true,true⟩,
    ⟨23,7,25,true,false⟩,
    ⟨32,25,8,true,true⟩],
   [(8,false),(11,false),(12,true),(10,true),(9,false)], [0,1,2], [], [false,false,false]⟩

def middleBT : Piece := ⟨30,
   [⟨6,12,0,false,true⟩,
    ⟨7,13,12,false,false⟩,
    ⟨25,23,13,false,true⟩,
    ⟨10,28,25,false,false⟩,
    ⟨23,20,24,true,true⟩,
    ⟨20,18,1,false,true⟩,
    ⟨18,16,19,true,true⟩,
    ⟨16,14,2,false,true⟩,
    ⟨14,8,15,true,true⟩,
    ⟨11,29,28,false,true⟩,
    ⟨27,26,24,false,true⟩,
    ⟨29,27,3,true,true⟩,
    ⟨22,21,19,false,true⟩,
    ⟨26,22,4,true,true⟩,
    ⟨15,9,17,true,false⟩,
    ⟨21,17,5,true,true⟩],
   [(5,false),(4,false),(3,false),(11,true),(10,false),(7,false),(6,true)], [0,1,2], [3,4,5], [false,false,false]⟩

def rightBottom : Piece := ⟨38,
   [⟨3,13,0,false,true⟩,
    ⟨4,14,13,false,false⟩,
    ⟨28,26,14,false,true⟩,
    ⟨9,34,28,false,false⟩,
    ⟨26,21,27,true,true⟩,
    ⟨21,19,1,false,true⟩,
    ⟨19,17,20,true,true⟩,
    ⟨17,15,2,false,true⟩,
    ⟨15,5,16,true,true⟩,
    ⟨10,35,34,false,true⟩,
    ⟨31,29,27,false,true⟩,
    ⟨35,31,36,true,true⟩,
    ⟨24,22,20,false,true⟩,
    ⟨29,24,30,true,true⟩,
    ⟨16,6,18,true,false⟩,
    ⟨22,18,23,true,true⟩,
    ⟨12,37,36,false,true⟩,
    ⟨33,32,30,false,true⟩,
    ⟨37,33,11,true,true⟩,
    ⟨23,7,25,true,false⟩,
    ⟨32,25,8,true,true⟩],
   [(8,false),(11,false),(12,true),(10,true),(9,false),(4,false),(3,true)], [0,1,2], [], [false,false,false]⟩

end MuThree.StripMass
