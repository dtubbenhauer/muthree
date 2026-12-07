import MuThree.StripColoredClosure

/-! Sum the actual boundary-word entries once, both unweighted and weighted
by the independently enumerated cups on the same exterior pigments. -/
namespace MuThree.StripMass.ColoredWords
open MuThree.StripMass.LocalMoments MuThree.StripMass.Norm MuThree.StripMoments MuThree.StripMass.Circuits

def matrixGain (p : Piece) (i j : Nat) :=
  (if p.west.isEmpty then 0 else potential i)-(if p.east.isEmpty then 0 else potential j)

def shiftedRead (h : Hist) (i j : Nat) (off : Int) : Jet :=
  ⟨h.getD (i,j,0-off) 0,h.getD (i,j,1-off) 0,h.getD (i,j,2-off) 0⟩

def fastSum {α : Type} (xs : List α) (f : α→Jet) : Jet :=
  xs.foldl (fun acc t => plus acc (f t)) zero

theorem fast_sum_correct {α : Type} (xs : List α) (f : α→Jet) : fastSum xs f=sum xs f := by
  have loop (ys : List α) (acc : Jet) :
      ys.foldl (fun v t => plus v (f t)) acc=plus acc (sum ys f) := by
    induction ys generalizing acc with
    | nil => simp [sum,plus,zero]
    | cons t ys ih =>
      rw [List.foldl_cons,ih,sum]; simp only [plus,Jet.mk.injEq]; omega
  rw [fastSum,loop]; cases sum xs f; simp [plus,zero]

def summedCheck (f : Frag) : Bool :=
  let p:=fragment f
  let entries:=(byBoundary p).toList
  let cupsH:=matchingCoordinates f
  let first:=transfer p
  let weighted:=Matching.mixedTransfer p (cups f)
  let n:=if p.west.isEmpty then 1 else 27
  let m:=if p.east.isEmpty then 1 else 27
  (List.range n).all (fun i => (List.range m).all (fun j =>
    decide (fastSum entries (fun (_,h) => read h i j)=shiftedRead first i j (matrixGain p i j)) &&
    decide (fastSum entries (fun (z,h) => prod (read h i j) (read (cupsH.getD z ∅) 0 0))=read weighted i j)))

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem summed_checked (f : Frag) : summedCheck f=true := by cases f <;> native_decide

def unary (f : Frag) (cup : Bool) (z : Nat) (i j : Fin 27) : Jet :=
  let w:=entryJet (fragment f) z i j
  if cup then prod w (read ((matchingCoordinates f).getD z ∅) 0 0) else w

def weightedLayer (f : Frag) (cup : Bool) : Layer (Fin 27) Nat :=
  ⟨(layer (fragment f)).alphabet,unary f cup,unary f cup⟩

theorem local_sums (f : Frag) (i j : Fin 27)
    (hi : i.val<(if (fragment f).west.isEmpty then 1 else 27))
    (hj : j.val<(if (fragment f).east.isEmpty then 1 else 27)) :
    sum (layer (fragment f)).alphabet (fun z => unary f false z i j) =
      shiftedRead (transfer (fragment f)) i j (matrixGain (fragment f) i j) ∧
    sum (layer (fragment f)).alphabet (fun z => unary f true z i j) =
      read (Matching.mixedTransfer (fragment f) (cups f)) i j := by
  have row := List.all_eq_true.mp (summed_checked f) i.val (List.mem_range.mpr hi)
  have point := List.all_eq_true.mp row j.val (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true,decide_eq_true_eq,fast_sum_correct] at point
  unfold layer; simp only [sum_map]
  have lookup (r : Nat×Hist) (mem : r∈(byBoundary (fragment f)).toList) :
      ((byBoundary (fragment f)).getD r.1 ∅)=r.2 := by
    obtain ⟨z,h⟩:=r
    simp [Std.HashMap.getD_eq_getD_getElem?,Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem]
  constructor
  · apply Eq.trans _ point.1
    apply sum_eq; rintro ⟨z,h⟩ hm
    simp only [unary,entryJet,Bool.false_eq_true,if_false]; rw [lookup (z,h) hm]
  · apply Eq.trans _ point.2
    apply sum_eq; rintro ⟨z,h⟩ hm
    simp only [unary,entryJet,if_true]; rw [lookup (z,h) hm]

end MuThree.StripMass.ColoredWords
