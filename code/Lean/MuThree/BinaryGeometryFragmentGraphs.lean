import MuThree.BinaryGeometryFragmentStars
import WebReduction.Graph
import WebReduction.Fragments

/-! Construct the four reflected ribbon fragments from their local signed
polygon-corner lists. Across darts are paired in the two banks of each
owned edge. Consecutive terms supply the two ends of a cycle link.
Marked exterior links acquire the two trivalent subdivisions and the
two pendant joins between the sheets. The bottom rails bypass each ear. -/
namespace MuThree.BinaryGeometry.FragmentGraphs
open MuThree.BinaryGeometry.Web MuThree.BinaryGeometry.MixedClosure MuThree.BinaryGeometry.DigonLaw
open MuThree.BinaryGeometry.FragmentStars MuThree.Double.Diagram MuThree.Double.Fragments

inductive End where
  | port (east : Bool) (row : Nat)
  | hub (e : Nat) (bank : Bool) (k : Port)
  | corner (v : Nat) (side : Bool) (branch : Branch)
  deriving DecidableEq
abbrev Link := End × End

def internal : Kind→List Nat
  | .left | .A => [4,5,6,7,8,9] | .D => [4,5,6] | .right => [4,5,6,7,8,9,10,11]

def owns (q : Kind) := (match q with | .left => [] | .A => [0] | _ => [0,1]) ++ internal q

def marks (q : Kind) : List Nat := (((rows q).zipIdx).filter fun r => r.1.1).map Prod.snd

def strand (upper bank : Bool) := (if upper then 2 else 0)+bank.toNat

def point (e : Nat) (bank : Bool) (k : Port) : End :=
  if e=2 ∨ e=3 then .port true (strand (e=2) bank) else .hub e bank k

def insideLink (a b : Nat×Bool) : Link := (point a.1 a.2 .backward,point b.1 (!b.2) .forward)

def cornerLinks (v : Nat) (r : Row Nat) : List Link :=
  match r.2 with
  | [] => []
  | x::xs =>
    let ordinary := ((x::xs).zip xs).map (fun (a,b) => insideLink a b)
    let last := (xs.getLast?).getD x
    if r.1 then ordinary ++ [
      (point last.1 last.2 .backward,.corner v false .exterior),
      (point x.1 (!x.2) .forward,.corner v true .exterior),
      (.corner v false .middle,.corner v true .middle)]
    else ordinary ++ [insideLink last x]

def westLinks (q : Kind) : List Link :=
  let take (e : Nat) := [false,true].map fun b =>
    (End.port false (strand (e=0) b), End.hub e b (if b then .forward else .backward))
  match q with
  | .left => []
  | .A => take 0 ++ [(.port false 0,.port true 0),(.port false 1,.port true 1)]
  | _ => take 0 ++ take 1

def links (q : Kind) : List Link :=
  (owns q).map (fun e=>(End.hub e false .across,End.hub e true .across)) ++
  (rows q).zipIdx.flatMap (fun (row,v) => cornerLinks v row) ++ westLinks q

def boundary : Kind→Nat | .left | .right => 8 | _ => 16

def portIndex (sheet : Bool) : Port→Nat
  | .across => 0 | .backward => if sheet then 2 else 1 | .forward => if sheet then 1 else 2

def idx (q : Kind) (sheet : Bool) : End→Nat
  | .port east row => (if east && q≠.left then 8 else 0)+(if sheet then 7-row else row)
  | .hub e b k => boundary q+6*(2*(owns q).idxOf e+b.toNat)+3*sheet.toNat+portIndex sheet k
  | .corner v b k => boundary q+6*(2*(owns q).length+2*(marks q).idxOf v+b.toNat)+3*sheet.toNat+
      portIndex sheet (member b k)

def connections (q : Kind) : List (Nat×Nat) :=
  [false,true].flatMap (fun s => (links q).map fun (a,b) => (idx q s a,idx q s b)) ++
  (marks q).flatMap (fun v => [false,true].map fun b =>
    (idx q false (.corner v b .pendant),idx q true (.corner v b .pendant)))

def raw (q : Kind) : Graph := Id.run do
  let size := boundary q+12*((owns q).length+(marks q).length)
  let mut graph := Array.replicate size size
  for (i,j) in connections q do
    graph := (graph.set! i j).set! j i
  return graph

def printed : Kind→Graph | .left => capL | .A => pieceA | .D => pieceD | .right => capR

/-- Propagate the port labels simultaneously across edges and cyclic turns.
The following certificate verifies the resulting map on every single dart. -/
def correspondence (q : Kind) : Array Nat := Id.run do
  let a := raw q
  let b := printed q
  let n := boundary q
  let mut ren := Array.replicate a.size a.size
  let mut queue := ((List.range n).map (fun i=>(i,i))).toArray
  let mut cur := 0
  for _ in [:3*a.size+n+1] do
    if cur≥queue.size then break
    let (x,y) := queue[cur]!
    cur := cur+1
    if ren[x]!≠a.size then continue
    ren := ren.set! x y
    queue := (queue.push (mate a x,mate b y)).push (rot n x,rot n y)
  return ren

def isoCheck (q : Kind) : Bool :=
  let a := raw q
  let b := printed q
  let n := boundary q
  let f := correspondence q
  a.size==b.size && valid n a && valid n b && f.size==a.size && decide f.toList.Nodup &&
  (List.range a.size).all (fun x =>
    f[x]!<b.size && (x≥n || f[x]! == x) && f[mate a x]! == mate b f[x]! && f[rot n x]! == rot n f[x]!)

/-- Each locally reconstructed tangle has a bijection of all darts to the
archived graph, fixing the boundary pointwise and preserving both edge
reversal and the cyclic successor at every interior vertex. -/
theorem diagram_certificate (q : Kind) : isoCheck q=true := by
  cases q <;> native_decide

structure DartIso (n : Nat) (a b : Graph) where
  map : Fin a.size → Fin b.size
  inv : Fin b.size → Fin a.size
  back (i) : inv (map i)=i
  forth (j) : map (inv j)=j
  boundary_fixed (i) (h : i.val<n) : (map i).val=i.val
  edge (i k) (h : mate a i.val=k.val) : mate b (map i).val=(map k).val
  cycle (i k) (h : rot n i.val=k.val) : rot n (map i).val=(map k).val

def forward (q : Kind) (x : Nat) := (correspondence q)[x]?.getD (printed q).size
def backward (q : Kind) (x : Nat) := (correspondence q).toList.idxOf x

set_option maxRecDepth 4000 in
theorem maps (q : Kind) :
    (∀ i : Fin (raw q).size, forward q i < (printed q).size ∧ backward q (forward q i)=i.val ∧
      (i.val<boundary q → forward q i=i.val) ∧
      mate (printed q) (forward q i)=forward q (mate (raw q) i) ∧
      rot (boundary q) (forward q i)=forward q (rot (boundary q) i)) ∧
    (∀ i : Fin (printed q).size, backward q i<(raw q).size ∧ forward q (backward q i)=i.val) := by
  cases q <;> native_decide

def dartIso (q : Kind) : DartIso (boundary q) (raw q) (printed q) where
  map i := ⟨forward q i,((maps q).1 i).1⟩
  inv i := ⟨backward q i,((maps q).2 i).1⟩
  back i := Fin.ext ((maps q).1 i).2.1
  forth i := Fin.ext ((maps q).2 i).2
  boundary_fixed i := ((maps q).1 i).2.2.1
  edge i _ h := (((maps q).1 i).2.2.2.1).trans (congrArg (forward q) h)
  cycle i _ h := (((maps q).1 i).2.2.2.2).trans (congrArg (forward q) h)

end MuThree.BinaryGeometry.FragmentGraphs
