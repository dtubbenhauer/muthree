import Applications.FlagBinaryExamples
import MuThree.OrdinaryNegativeLegs
/-! Aligned cuts of the five alternating ordinary chains on p. 3.
The rotation and involution are read from the actual sewn axial charts.
Splitting each marked matching arc leaves its two physical free legs. -/
namespace MuThree.Application.FlagAxialTable
open MuThree.OrdinaryMixed MuThree.StripAxial MuThree.Double.Diagram MuThree.FlagLabels
open FlagBinaryExamples

structure Port where
  pos : Nat×Nat
  name : Address
  turn : Nat×Nat
  negative : Bool
  deriving Inhabited

def ports (ms : List Bool) : Array Port := ((List.range (ms.length+1)).flatMap (fun i=>
  let c:=chartAt ms i
  let f:=OrdinaryMixed.frame c
  ((List.range f.graph.size).drop f.bound).map (fun j=>
    ⟨(i,j),shift i (f.name j),(i,rot f.bound j),OrdinaryNegativeLegs.selected c false j⟩))).toArray

structure Model where
  ends : Array Nat
  turn : Array Nat
  leaf : Array Bool
  neg : Array Bool
  deriving Inhabited

def model (ms : List Bool) : Model :=
  let P:=ports ms
  ⟨P.map (fun d=>P.findIdx (fun e=>e.name=across d.name)),
   P.map (fun d=>P.findIdx (fun e=>e.pos=d.turn)),P.map (·.name.free),P.map (·.negative)⟩

/-- For an open face walk the outgoing boundary ray is its sector.
For a closed walk the minimum dart is its face representative. -/
def face (M : Model) (start : Nat) := Id.run do
  let mut j:=start
  let mut least:=j
  for _ in [:M.ends.size+1] do
    if M.leaf[j]! then return j
    j:=M.turn[M.ends[j]!]!
    least:=min least j
    if j=start then return least
  return M.ends.size

structure Disk where
  roster : Array Nat
  G : Array (List Nat)
  deriving Inhabited

def disk (M : Model) : Disk := Id.run do
  let N:=M.ends.size
  let faces:=(Array.range N).map (face M)
  let mut graph:=Array.replicate N ([] : List Nat)
  let mut rim:=#[]
  let mut j:=M.leaf.findIdx id
  for _ in [:M.leaf.count true] do
    rim:=rim.push j
    j:=faces[M.turn[j]!]!
  for i in [:N] do
    let a:=faces[i]!
    let b:=if M.leaf[i]! then faces[M.turn[i]!]! else faces[M.ends[i]!]!
    graph:=graph.modify a (b::·)
    graph:=graph.modify b (a::·)
  return ⟨rim,graph⟩

def distances (T : Disk) (j : Nat) : Array Nat := Id.run do
  let mut level:=Array.replicate T.G.size T.G.size
  level:=level.set! j 0
  let mut next:=[j]
  for t in [:T.G.size] do
    if next.isEmpty then break
    let mut more:=[]
    for a in next do
      for b in T.G[a]! do
        if level[b]! = T.G.size then
          level:=level.set! b (t+1)
          more:=b::more
    next:=more
  return level

def shapeAt (M : Model) (T : Disk) (i : Nat) (rev : Bool) : Option (List Nat×List Nat) := do
  let n:=T.roster.size
  let order:=(List.range n).map (fun j=>T.roster[(i+j)%n]!)
  let d:=T.roster[i]!
  if M.ends[d]! ≠ order[1]! then none else
  let dep:=distances T d
  let ws:=order.map (fun q=>if M.neg[q]! != rev then 2 else 1)
  let upper:=(order.map (fun q=>((dep[q]! : Nat):Int)))++[0]
  let lower:=(List.range (n+1)).map (fun j=>(if j%2=0 then 0 else 1:Int))
  let shape:=fun values=>(localTable (n/2) ws values false).map List.length
  return (shape lower,shape upper)

/-- Each ordinary non-boundary edge has its true reciprocal dart.
The turning cycles have length three. Every marked arc pairs two consecutive
boundary legs with opposite colors and every boundary leg occurs once. -/
def chartOK (ms : List Bool) (M : Model) (T : Disk) : Bool := Id.run do
  let P:=ports ms
  let N:=P.size
  let f:=(Array.range N).map (face M)
  return decide (P.toList.map (·.name)).Nodup && T.roster.toList.Nodup &&
    T.roster.size=6*(ms.length+2) && T.roster.size=M.leaf.count true &&
    (List.range N).all (fun d=> M.ends[d]!<N && M.turn[d]!<N && f[d]!<N &&
      M.ends[M.ends[d]!]! =d && M.turn[M.turn[M.turn[d]!]!]! =d &&
      P[M.ends[d]!]!.name=across P[d]!.name && P[M.turn[d]!]!.pos=P[d]!.turn) &&
    (List.range T.roster.size).all (fun j=>
      let a:=T.roster[j]!
      let b:=T.roster[(if j%2=0 then j+1 else j-1)%T.roster.size]!
      M.leaf[a]! && M.ends[a]! == b && M.neg[a]! != M.neg[b]!)

/-- The reported face distances are certified by the edge inequalities,
a unique zero and a decreasing neighboring face for every positive level. -/
def checkDistances (T : Disk) : Bool :=
  let r:=T.roster[0]!
  let h:=distances T r
  h[r]! == 0 && (List.range T.G.size).all (fun q=>
    let ns:=T.G[q]!
    ns.isEmpty || (decide (h[q]! = 0 ↔ q=r) &&
      ns.all (fun b=>b<T.G.size && q∈T.G[b]! && h[b]!≤h[q]!+1) &&
      (q=r || ns.any (fun b=>h[b]!+1=h[q]!))))

def marks (n : Nat) := (List.range (n-1)).map (fun j=>j%2==0)

def table : List (List Nat×List Nat) :=
  [([3,3,3],[5,3,1]),([5,4,4],[7,5,1]),([6,6,6],[10,6,2]),([8,7,7],[12,8,2]),([9,9,9],[15,9,3])]

def certified (n : Nat) (v : List Nat×List Nat) : Bool :=
  let ms:=marks n
  let M:=model ms
  let T:=disk M
  chartOK ms M T && checkDistances T && shapeAt M T 0 false=some v

theorem alternating_five : table.zipIdx.all (fun (v,j)=>certified (j+1) v)=true := by native_decide

/-- Every aligned sector of the one-flower disk gives the displayed pair,
including the red cut in the opening figure, in either global coloring. -/
def everyFlowerCut : Bool := Id.run do
  let M:=model []
  let T:=disk M
  for j in [:T.roster.size] do
    for rev in [false,true] do
      match shapeAt M T j rev with
      | none=>pure ()
      | some v=>if v≠([3,3,3],[5,3,1]) then return false
  return true

theorem opening : everyFlowerCut=true := by native_decide

end MuThree.Application.FlagAxialTable
