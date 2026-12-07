import MuThree.StripMassFull
import MuThree.StripChainGeometry

/-! Physical grading of the ordinary-chain double, Appendix CA.1. On one
layer keep the original split/merge/cup amplitudes. On its reflection apply
the opposite generator to the same pigments (a split becomes a merge and a
cup a cap, with the order of the parallel wires fixed). Gauge powers cancel
at every cut. The loss from the boundary degree is computed before contraction.
All Laurent coefficients on every local free boundary and ordered pair of
seams are compared; these finite equations propagate over an arbitrary word.
-/
namespace MuThree.StripMass.Double
open MuThree.StripMass MuThree.StripMass.Norm
open MuThree.StripMass.Markings (Mark)

def vertexWeight (split : Bool) (i j : Nat) : Int :=
  if split then (if i>j then 1 else 0) else (if i<j then -1 else 0)

theorem local_transpose (s : Bool) (i j : Nat) (distinct : i≠j) :
    vertexWeight s i j - vertexWeight (!s) i j = (if s then (1:Int) else -1) := by
  cases s <;> by_cases h : i<j <;>
    simp [vertexWeight,h,show (i>j) ↔ ¬i<j by omega]

/-- Number of true output ports minus true input ports. -/
def gain (p : Piece) : Int :=
  (freeWires p).length + (p.east.length:Int) - (p.west.length:Int)

/-- Laurent degree on the reflected fragment using its true local operators.
A reflected cup/cap has degree c-2 on colors AC, BB, CA. The west bending
weights are removed for both layers. -/
def mirrorWeight (p : Piece) (w : Array Nat) : Int :=
  let vertices := (p.vertices.map fun v =>
    vertexWeight (!v.split) (label v.negative w[v.left]!) (label v.negative w[v.right]!)).sum
  let caps := (p.cups.map fun (j,s) => (label s w[j]! : Int)-2).sum
  let bends := ((p.west.zip p.unbend).map fun (j,s) => (label s w[j]! : Int)-2).sum
  vertices+caps-bends

/-- Reindex the seam (and the still-free exterior) by the complementary
pigment. The same index is used by both pieces at a join. -/
def oppositeIndex (w : Array Nat) (ports : List Nat) :=
  ports.foldl (fun z j => 3*z+(2-w[j]!)) 0

/-- Sum the physical double in the grading *below its candidate top power*.
The unreflected layer accounts for the allowed boundary degree, while the
reflected layer contributes the negative of its independently computed
exponent. Their sum is gain(p) minus the sum of the actual two exponents. -/
def physicalLayer (mirror : Bool) (p : Piece) : Entries :=
  let free := freeWires p
  enumerate p (fun w d out =>
    let i := oppositeIndex w p.west
    let j := oppositeIndex w p.east
    let loss := if mirror then -(mirrorWeight p w) else gain p-d
    let e := loss + (if p.west.isEmpty then 0 else potential i) - (if p.east.isEmpty then 0 else potential j)
    let b := oppositeIndex w free
    let k := (i,j,e)
    let h := out.getD b ∅
    out.insert b (h.insert k (h.getD k 0+1))) p.vertices (Array.replicate p.wires 3) 0 ∅

/-- Match two independent layers along all free boundary wires, keeping
their respective left and right seam values independent. -/
def pairGroups (x y : Hist) (out : Hist) : Hist :=
  x.toList.foldl (fun out ((i,j,d),a) =>
    y.toList.foldl (fun out ((k,l,e),b) =>
      let t := (27*i+k,27*j+l,d+e)
      out.insert t (out.getD t 0+a*b)) out) out

def full (p : Piece) : Hist :=
  let a := physicalLayer false p
  let b := physicalLayer true p
  a.toList.foldl (fun out (z,x) => pairGroups x (b.getD z ∅) out) ∅

theorem sorted_members (h : Hist) : (ordered h).Perm h.toList :=
  List.mergeSort_perm _ _

def same (a b : Hist) := ordered a == ordered b

theorem same_get (a b : Hist) (h : same a b=true) (key : Nat × Nat × Int) :
    a.getD key 0=b.getD key 0 := by
  have e : ordered a=ordered b := by simpa [same] using h
  have perm := (sorted_members a).symm.trans (e ▸ sorted_members b)
  have mem : ∀ z, z∈a.toList ↔ z∈b.toList := fun _ => perm.mem_iff
  cases ha : a[key]? with
  | none =>
    cases hb : b[key]? with
    | none => simp [Std.HashMap.getD_eq_getD_getElem?,ha,hb]
    | some v =>
      have hm := (mem (key,v)).mpr (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hb)
      have := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hm
      simp_all
  | some v =>
    have hb := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp
      ((mem (key,v)).mp (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr ha))
    simp [Std.HashMap.getD_eq_getD_getElem?,ha,hb]

inductive Kind where
  | single | left | topMiddle | bottomMiddle | topRight | bottomRight
  deriving DecidableEq, Repr

def piece : Kind → Piece
  | .single => StripMass.single
  | .left => leftCap
  | .topMiddle => middleCell
  | .bottomMiddle => middleBT
  | .topRight => rightCap
  | .bottomRight => rightBottom

set_option maxRecDepth 40000
set_option maxHeartbeats 0

/-- All reflected and unreflected pair colorings with their actual local
weights, compared at every ordered pair of seams and every Laurent degree. -/
theorem physical_weights (k : Kind) : same (full (piece k)) (product (piece k))=true := by
  cases k <;> native_decide

theorem physical_sorted (k : Kind) : ordered (full (piece k))=ordered (product (piece k)) := by
  simpa [same] using physical_weights k

theorem physical_rows (k : Kind) : rowsOf (full (piece k))=rowsOf (product (piece k)) := by
  unfold rowsOf; rw [physical_sorted]

def middleKind : Mark → Kind | .top => .topMiddle | .bottom => .bottomMiddle
def rightKind : Mark → Kind | .top => .topRight | .bottom => .bottomRight

def suffix (m : Mark) : List Mark → Full.Col
  | [] => Full.act (rowsOf (full (piece (rightKind m)))) Full.vacuum
  | a::ms => Full.act (rowsOf (full (piece (middleKind a)))) (suffix m ms)

theorem suffix_eq (m : Mark) (ms : List Mark) : suffix m ms=Full.suff m ms := by
  induction ms with
  | nil => rw [suffix,physical_rows]; cases m <;> rfl
  | cons a ms ih => rw [suffix,physical_rows,ih]; cases a <;> rfl

/-- Actual number of exterior legs, counted from the named cut fragments. -/
def boundarySize (m : Mark) (ms : List Mark) : Int :=
    gain leftCap + (ms.map (fun a => gain (piece (middleKind a)))).sum + gain (piece (rightKind m))

theorem legs (m : Mark) (ms : List Mark) : boundarySize m ms=6*((ms.length:Int)+2)+6 := by
  have small : gain leftCap=11 ∧ (∀ a : Mark, gain (piece (middleKind a))=6) ∧
      (∀ a : Mark, gain (piece (rightKind a))=7) := by
    exact ⟨by decide,(fun | .top => by decide | .bottom => by decide),
      (fun | .top => by decide | .bottom => by decide)⟩
  have sum : (ms.map (fun a => gain (piece (middleKind a)))).sum=6*(ms.length:Int) := by
    induction ms with
    | nil => rfl
    | cons a ms ih => simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ,ih]; rw [small.2.1]; omega
  unfold boundarySize; rw [small.1,sum,small.2.2]; omega

/-- Coefficient in the graded contraction of a layer and its reflection.
The argument d is the exponent in the physical bracket. A loss of b-d
from b is exactly the sum of the local allowed powers minus the two
physical layer exponents, as used in physicalLayer. -/
def bracket (m : Mark) (ms : List Mark) (d : Int) :=
  Full.fullClose (full leftCap) (suffix m ms) (boundarySize m ms-d)

theorem bracket_eq (m : Mark) (ms : List Mark) (d : Int) :
    bracket m ms d = Full.normalized m ms (boundarySize m ms-d) := by
  unfold bracket Full.normalized Full.fullClose
  rw [suffix_eq,show ordered (full leftCap)=ordered Norm.leftH from physical_sorted .left]

/-- CA.1 for n≥2, with no six-state assumptions. -/
theorem ordinary_chain_double (m : Mark) (ms : List Mark) :
    let n := (ms.length:Int)+2
    bracket m ms (6*n+6)=2 ∧ ∀ d, 6*n+6<d → bracket m ms d=0 := by
  dsimp only
  have H := Full.all_markings m ms
  constructor
  · rw [bracket_eq,legs,Int.sub_self,H.2]
  · intro d hd; rw [bracket_eq,legs]; exact H.1 _ (by omega)

theorem single_flower_double :
    let coefficient := fun d : Int => (full StripMass.single).getD (0,0,gain StripMass.single-d) 0
    coefficient 12=2 ∧ ∀ d, 12<d → coefficient d=0 := by
  dsimp only
  have size : gain StripMass.single=12 := by decide
  rw [size]
  constructor
  · exact (same_get _ _ (physical_weights .single) _).trans Norm.single_norm.1
  · intro d hd
    rw [show (full StripMass.single).getD (0,0,12-d) 0 = Norm.singleH.getD (0,0,12-d) 0 from
      same_get _ _ (physical_weights .single) _]
    cases he : Norm.singleH[(0,0,12-d)]? with
    | none => simp [Std.HashMap.getD_eq_getD_getElem?,he]
    | some v =>
      have hmem := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr he
      have h := List.all_eq_true.mp Full.local_support.1 _ hmem
      simp at h; omega

end MuThree.StripMass.Double
