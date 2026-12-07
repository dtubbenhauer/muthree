import MuThree.StripMassCount

/-! Independently evaluate the double by coupling *two colorings* at every
uncut boundary wire. The squared-coordinate contraction needs no six-state
digon/square reduction. Both layers have their own seam pigment triple. -/
namespace MuThree.StripMass.Norm
open MuThree.StripMass

/-- Non-seam dangling wires, in a fixed order common to the two layers. -/
def freeWires (p : Piece) :=
  let incidences := p.vertices.flatMap fun v => [v.left,v.right,v.third]
  (List.range p.wires).filter (fun w => incidences.count w=1 && w ∉ p.west && w ∉ p.east)

abbrev Entries := Std.HashMap Nat Hist

def byBoundary (p : Piece) : Entries :=
  let free := freeWires p
  enumerate p (fun w d out =>
    let i := indexCut w p.west
    let j := indexCut w p.east
    let e := d+(if p.west.isEmpty then 0 else potential i)-(if p.east.isEmpty then 0 else potential j)
    let b := indexCut w free
    let k := (i,j,e)
    let h := out.getD b ∅
    out.insert b (h.insert k (h.getD k 0+1))) p.vertices (Array.replicate p.wires 3) 0 ∅

/-- Tensor dot product at the free boundary, retaining each layer's own
independent seam colors and all Laurent degrees. -/
def collate (group : Hist) (out : Hist) : Hist :=
  let terms := group.toList
  terms.foldl (fun out ((i,j,e),a) =>
    terms.foldl (fun out ((i',j',f),b) =>
      let k := (27*i+i',27*j+j',e+f)
      out.insert k (out.getD k 0+a*b)) out) out

def product (p : Piece) : Hist :=
  (byBoundary p).toList.foldl (fun out (_,h) => collate h out) ∅

def leftH := product leftCap
def rightH := product rightCap
def singleH := product single

/-- Store all nonnegative degrees of each sparse row. The degree bounds in
StripMassFull check that every full local product entry meets this condition. -/
def rowsOf (hist : Hist) : Array (List (Fin 729 × Nat × Int)) :=
  (ordered hist).foldl (fun rows ((i,j,e),a) =>
    if h : i<729 ∧ j<729 ∧ 0≤e then
      rows.set! i ((⟨j,h.2.1⟩,e.toNat,a)::rows[i]!)
    else rows) (Array.replicate 729 [])

def matrixRows := rowsOf (product middleCell)

abbrev Index := Fin 729 × Fin 3
abbrev Column := Index → Int

def r : Column := fun (i,d) => rightH.getD (i.val,0,(d.val:Int)) 0

/-- The coefficient of v^d in each suffix row, for d=0,1,2. -/
def applyRows (rows : Array (List (Fin 729 × Nat × Int))) (x : Column) : Column := fun (i,d) =>
  (rows[i.val]!.map (fun (j,e,a) =>
    if h : e≤d.val then a*x (j,⟨d.val-e,by omega⟩) else 0)).sum

def closeWith (left : Hist) (d : Fin 3) (x : Column) : Int :=
  ((ordered left).map (fun ((_,i,e),a) =>
    if h : i<729 ∧ 0≤e ∧ e≤d.val then a*x (⟨i,h.1⟩,⟨d.val-e.toNat,by omega⟩) else 0)).sum

def mul := applyRows matrixRows
def shut := closeWith leftH

def it : Nat → Column → Column
  | 0,x => x
  | k+1,x => mul (it k x)

def minus (x y : Column) : Column := fun i => x i-y i
def times (t : Int) (x : Column) : Column := fun i => t*x i

def g := minus (mul r) r
def h := minus (mul g) g

set_option maxRecDepth 50000
set_option maxHeartbeats 0
attribute [local irreducible] leftH rightH singleH matrixRows

theorem single_norm : singleH.getD (0,0,0) 0=2 ∧ singleH.getD (0,0,2) 0=80 := by native_decide

theorem identities :
    (∀ i : Fin 729, ∀ d : Fin 3, mul h (i,d) = 3*h (i,d)) ∧
    shut 2 r=209 ∧ shut 2 g=357 ∧ shut 2 h=676 ∧
    shut 0 r=2 ∧ shut 0 g=0 ∧ shut 0 h=0 := by native_decide

end MuThree.StripMass.Norm
