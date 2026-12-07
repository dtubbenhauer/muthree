import MuThree.PrismAssembly
import WebReduction

/-! Raw boundary-fixed check of the local tangle relations used in
PrismRungs. Ports 0,1 are the left ends (inner,outer) and 2,3 the
right ends. A capped single rung retains its right two ends. Within a
hub the encoded rotation is across, backward, forward, exactly 'turn'. -/
namespace MuThree.PrismRungs
open BinaryGeometry.Web Double.Diagram

def number : Port → Nat | .across => 0 | .backward => 1 | .forward => 2
def port (i : Nat) : Port := if i%3=0 then .across else if i%3=1 then .backward else .forward
def slot (b col : Nat) (f : LocalFlag) := b+6*col+3*f.1.toNat+number f.2

/-- Read the actual individual rung boxes into a finite strip of width n.
Capping the left end reconnects its exposed inner and outer sockets. -/
def ribbonStrip (n : Nat) (cap : Bool) : Graph :=
  let b := if cap then 2 else 4
  Array.ofFn (n:=b+6*n) fun k =>
    let d := k.val
    if d<b then
      let right := cap || decide (2≤d)
      slot b (if right then n-1 else 0) (rungBox.socket (right,decide (d%2=1)))
    else
      let col := (d-b)/6
      let row := decide (((d-b)/3)%2=1)
      match rungBox.partner (row,port (d-b)) with
      | .inl h => slot b col h
      | .inr (bank,r) =>
        if bank then
          if col+1=n then (if cap then 0 else 2)+r.toNat
          else slot b (col+1) (rungBox.socket (false,r))
        else if col=0 then
          if cap then slot b 0 (rungBox.socket (false,!r)) else r.toNat
        else slot b (col-1) (rungBox.socket (true,r))

def localImage (b : Nat) (g : Graph) (side : Bool) : Option (Nat × Graph × Nat) := do
  let f ← chooseFace b g
  let (out,circles) ← smooth b g f side
  let final ← terminal b out
  return (f.length,final,circles)

def straight : Graph := #[2,3,0,1]
def foldBack : Graph := #[1,0,3,2]

theorem local_square : let g := ribbonStrip 2 false
    valid 4 g=true ∧
    ((localImage 4 g false=some (4,straight,0) ∧ localImage 4 g true=some (4,foldBack,0)) ∨
     (localImage 4 g true=some (4,straight,0) ∧ localImage 4 g false=some (4,foldBack,0))) := by
  native_decide

theorem local_digon : let g := ribbonStrip 1 true
    valid 2 g=true ∧ localImage 2 g false=some (2,#[1,0],0) := by
  native_decide

end MuThree.PrismRungs
