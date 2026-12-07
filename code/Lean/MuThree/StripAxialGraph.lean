import MuThree.StripChainGeometry
import WebReduction.Graph

/-! Coordinates, cuts and cyclic incidence of the doubles of the marked
axial flower chains. All coordinates are integral in the source's scale. -/
set_option Elab.async false
namespace MuThree.StripAxial
open MuThree.StripChainGeometry
abbrev P := Int × Int
abbrev Edge := P × P

def plus (p q : P) : P := (p.1+q.1,p.2+q.2)
def minus (p q : P) : P := (p.1-q.1,p.2-q.2)
def xy (p : P) : P := (center p,9*(p.2-p.1))
def corners : List P := [(3,-9),(6,0),(3,9),(-3,9),(-6,0),(-3,-9)]
def tilePoints (p : P) := corners.map (plus (xy p))
def pointLt (p q : P) := p.1<q.1 || (p.1==q.1 && p.2<q.2)
def edge (a b : P) : Edge := if pointLt a b then (a,b) else (b,a)
def tileSides (p : P) := (List.range 6).map (fun j=>
  let pts:=tilePoints p
  edge pts[j]! pts[(j+1)%6]!)

structure Chart where
  west : Option Bool
  east : Option Bool
  deriving DecidableEq, Repr
/-- An adjacent mark is true for top and false for bottom. Missing marks are the free ends. -/
def joinTile (j : Int) (top : Bool) : P := if top then (j,j+1) else (j+1,j)
def centerPresent (c : Chart) (j : Int) :=
  j==0 || (j==(-1) && c.west.isSome) || (j==1 && c.east.isSome)
def tiles (c : Chart) : List P :=
  ([-1,0,1].filter (centerPresent c)).flatMap (fun j=>offsets.map (translate j)) |>.eraseDups
def marks (c : Chart) := (c.west.map (joinTile (-1))).toList++(c.east.map (joinTile 0)).toList
def sides (fs : List P) := (fs.flatMap tileSides).eraseDups
def owners (fs : List P) (e : Edge) := fs.filter (fun t=>(tileSides t).contains e)
def thirds (p q : P) (j : Int) : P := (((3-j)*p.1+j*q.1)/3,((3-j)*p.2+j*q.2)/3)
structure SplitSide where
  owner : P
  base : Edge
  first : P
  second : P
  deriving Repr, DecidableEq
def splits (fs marked : List P) : Option (List SplitSide) := marked.mapM (fun t=> do
  let [e] := (tileSides t).filter (fun e=>owners fs e==[t]) | none
  return ⟨t,e,thirds e.1 e.2 1,thirds e.1 e.2 2⟩)
def splitEdges (fs : List P) (ss : List SplitSide) : List Edge :=
  ((sides fs).filter (fun e=>!(ss.any (fun s=>s.base==e)))) ++
  (ss.flatMap (fun s=>[edge s.base.1 s.first,edge s.first s.second,edge s.second s.base.2]))
def neighbors (edges : List Edge) (v : P) : List P := edges.filterMap (fun (a,b)=>
  if a=v then some b else if b=v then some a else none)
def interiorPoints (es : List Edge) := (es.flatMap (fun (a,b)=>[a,b])).eraseDups

structure Ray where
  target : P
  free : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Complete every bivalent vertex by the source's exterior leg. -/
def incident (fs : List P) (ss : List SplitSide) (es : List Edge) (v : P) : Option (List Ray) := do
  let vs:=neighbors es v
  let rods:=vs.map (fun p=>(⟨p,false⟩:Ray))
  if vs.length=3 then return rods
  if vs.length≠2 then none else
    let dir ← match ss.find? (fun t=>t.first==v || t.second==v) with
      | some t => do
        let [o] := (directions.map (plus t.owner)).filter (fun a=>!fs.contains a) | none
        pure (minus (xy o) (xy t.owner))
      | none => do
        let [o] := fs.filter (fun t=>(tilePoints t).contains v) | none
        pure (minus v (xy o))
    return rods++[⟨plus v dir,true⟩]

def inSlab (c : Chart) (v : P) := (c.west.isNone || (-11)<v.1) && (c.east.isNone || v.1<7)
def halfPlane (v : P) : Nat := if 0<v.2 || (v.2==0 && 0<v.1) then 0 else 1
def rayLE (v a b : P) : Bool :=
  let p:=minus a v;let q:=minus b v
  if halfPlane p≠halfPlane q then halfPlane p<halfPlane q else p.1*q.2-p.2*q.1≥0

structure Star where
  atPoint : P
  rays : List Ray
  deriving Repr, Inhabited
def starsFrom (c : Chart) (fs marked : List P) : Option (List Star) := do
  let ss←splits fs marked
  let es:=splitEdges fs ss
  let vs:=((interiorPoints es).filter (inSlab c)).mergeSort pointLt
  vs.mapM fun v=> do
    let rays←incident fs ss es v
    return ⟨v,rays.mergeSort (fun a b=>rayLE v a.target b.target)⟩

def stars (c : Chart) := starsFrom c (tiles c) (marks c)

/-- One ray for each side of the reflection. Missing neighbors occur on a straight ordered cut. -/
structure Port where
  east : Bool
  opposite : Bool
  height : Int
  dart : Nat
  deriving DecidableEq, Repr, Inhabited
def portLE (a b : Port) :=
  if a.east≠b.east then !a.east else if a.opposite≠b.opposite then !a.opposite
  else if a.opposite then b.height≤a.height else a.height≤b.height
def numPorts (c : Chart) := (if c.west.isSome then 6 else 0)+(if c.east.isSome then 6 else 0)

def doubledFrom (c : Chart) (atVertices : Option (List Star)) : Option MuThree.Double.Diagram.Graph := do
  let vtx←atVertices
  let pts:=vtx.map Star.atPoint
  let ports:=numPorts c
  let slot := fun (i : Nat) (other : Bool) (j : Nat)=>ports+6*i+(if other then 3+(2-j) else j)
  let size:=ports+6*vtx.length
  let mut a:=Array.replicate size size
  let mut border : List Port := []
  for i in [:vtx.length] do
    let st:=vtx[i]!
    if st.rays.length≠3 then failure
    for j in [:3] do
      let ray:=st.rays[j]!
      for other in [false,true] do
        let d:=slot i other j
        if ray.free then a:=a.set! d (slot i (!other) j)
        else if ray.target∈pts then
          let b:=pts.idxOf ray.target
          let t←vtx[b]!.rays.findIdx? (fun p=>!p.free && p.target==st.atPoint)
          a:=a.set! d (slot b other t)
        else
          if ray.target.2≠st.atPoint.2 then failure
          border:=⟨ray.target.1≥7,other,st.atPoint.2,d⟩::border
  let seam:=border.mergeSort portLE
  if seam.length≠ports then failure
  for j in [:ports] do
    let t:=seam[j]!
    a:=(a.set! j t.dart).set! t.dart j
  if !MuThree.Double.Diagram.valid ports a then failure
  return a

def doubled (c : Chart) := doubledFrom c (stars c)

end MuThree.StripAxial
