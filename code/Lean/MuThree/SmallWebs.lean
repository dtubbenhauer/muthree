import MuThree.SmallWebData
import MuThree.BinaryGeometryPairing
import WebReduction
import MuThree.FlowerPairing

/-! Finite disk certificates for the actual flower and top-marked theta.
A dart represents a vertex's incident half-edge. The face permutation
crosses the edge and takes the next counterclockwise dart at the vertex.
A matching is computed anew by deleting all selected boundaries. -/
namespace MuThree.SmallWebs
open Double.Diagram BinaryGeometry.Pairing

structure Web where
  b : Nat
  g : Graph
  chosen : List Nat
  coloring : Array Bool

def flower : Web := ⟨Data.flowerLegs, Data.flower, Data.flowerSelected, Data.flowerColor⟩
def theta : Web := ⟨Data.thetaLegs, Data.theta, Data.thetaSelected, Data.thetaColor⟩

def advance (w : Web) (i : Nat) := rot w.b (mate w.g i)
def walk (w : Web) (s : Nat) : List Nat := Id.run do
  let mut now := s
  let mut result := []
  for _ in [:w.g.size+1] do
    result := now::result
    now := advance w now
    if now=s then return result.reverse
  return []

def faces (w : Web) := (List.range w.g.size).map (walk w) |>.filter fun f =>
  !f.isEmpty && f.head?=f.min?
def red (w : Web) := w.chosen.map (walk w)
def contact (w : Web) (i : Nat) : Option Nat := (red w).findIdx? (fun f => f.contains i)
def bonds (w : Web) : List (Nat × Nat) := (List.range w.g.size).filterMap fun d => do
  let j := mate w.g d
  guard (d<j)
  let a ← contact w d
  let b ← contact w j
  return (a,b)

def gray (w : Web) (f : List Nat) : List Nat :=
  (f.map (rot w.b)).filterMap fun d =>
    if (contact w d).isNone && (contact w (mate w.g d)).isNone then some (mate w.g d) else none
def pairs (w : Web) := (red w).map (gray w) |>.filter (!·.isEmpty)
def matching (w : Web) (i : Nat) : Nat :=
  let pair := ((pairs w).find? (·.contains i)).getD []
  (pair.find? (· != i)).getD w.b

/-- Glue the two legs of each forced gray pair. The inner trivalent
vertices and their cyclic orders keep their physical names. -/
def mixed (w : Web) : Graph := Array.ofFn (n:=w.g.size-w.b) fun i =>
  let j := mate w.g (w.b+i.val)
  (if j<w.b then mate w.g (matching w j) else j)-w.b

def vertex (w : Web) (h : Nat) := if h<w.b then h else w.b+(h-w.b)/3
def vcount (w : Web) := w.b+(w.g.size-w.b)/3

def neighbors (w : Web) (v : Nat) := (List.range w.g.size).filterMap fun d =>
  if vertex w d=v then some (vertex w (mate w.g d)) else none

def expand (w : Web) (v : List Nat) := (v++v.flatMap (neighbors w)).eraseDups

/-- Full connectedness, Euler characteristic two after capping all face
walks, bipartiteness, and all bounded face lengths at least six. -/
def planarWeb (w : Web) := valid w.b w.g &&
  ((List.range (vcount w)).foldl (fun vs _ => expand w vs) [0]).length=vcount w &&
  (faces w).length+vcount w=w.g.size/2+2 &&
  ((faces w).filter (fun f => f.any (·<w.b))).length=1 &&
  (faces w).all (fun f => f.any (·<w.b) || 6≤f.length) &&
  w.coloring.size=vcount w && (List.range w.g.size).all (fun h =>
    w.coloring[vertex w h]! != w.coloring[vertex w (mate w.g h)]!)

def covered (w : Web) (d : Nat) := (contact w d).isSome || (contact w (mate w.g d)).isSome

def properSelection (w : Web) := (List.range w.g.size).all fun d =>
  (d<w.b || !(contact w d).isSome || !(contact w (rot w.b d)).isSome ||
    !(contact w (rot w.b (rot w.b d))).isSome) &&
  (covered w d || d<w.b || mate w.g d<w.b)

def reducedMatching (w : Web) := properSelection w && w.chosen.Nodup && (red w).all (fun f => f∈faces w && f.all (w.b≤·)) &&
  ((bonds w).all fun (i,j) => i≠j) &&
  ((red w).map (gray w)).all (fun g => g.isEmpty || g.length=2) &&
  (((pairs w).flatten.mergeSort)=List.range w.b) &&
  (List.range w.b).all (fun i => matching w (matching w i)=i && matching w i≠i &&
    w.coloring[i]! != w.coloring[matching w i]!)

def quota (w : Web) (i : Nat) := (red w)[i]!.length/2-2
def source (mask : Nat) (i : Nat) (edge : Nat × Nat) := if mask.testBit i then edge.2 else edge.1
def localFits (edges : List (Nat × Nat)) (quotas : List Nat) (mask : Nat) :=
  quotas.zipIdx.all fun (q,f) => (edges.zipIdx.countP fun (e,i) => source mask i e=f)=q

def quotas (w : Web) := (red w).map fun f => f.length/2-2

def orientations (w : Web) :=
  let edges := bonds w
  let qs := quotas w
  (List.range (2^edges.length)).filter (localFits edges qs)

/-- The proper-subset shortage in §3B on the induced red graph. -/
def minimal (w : Web) :=
  let qs := (quotas w).zipIdx
  let es := bonds w
  let count := 2^qs.length
  (List.range count).all fun m =>
    m=0 || m+1=count || (es.countP fun (i,j) => m.testBit i && m.testBit j) <
      ((qs.filter (fun (_,i) => m.testBit i)).map Prod.fst).sum

def monic (w : Web) := ((bracket 0 (mixed w)).map fun p =>
    p.getD (0,(w.b:Int)) 0=1 &&
      p.toList.all (fun ((k,d),_) => k=0 && d≤(w.b:Int))).getD false

def certified (w : Web) (n : Nat) := planarWeb w && reducedMatching w && minimal w &&
  (orientations w).length=n && valid 0 (mixed w) && monic w

set_option maxRecDepth 10000 in
theorem flower_certificate : certified flower 2 = true := by native_decide
set_option maxRecDepth 10000 in
theorem theta_certificate : certified theta 3 = true := by native_decide

theorem features (w : Web) (n : Nat) (h : certified w n=true) :
    planarWeb w=true ∧ reducedMatching w=true ∧ minimal w=true ∧
      (orientations w).length=n ∧ valid 0 (mixed w)=true ∧ monic w=true := by
  simpa only [certified,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h

end MuThree.SmallWebs
