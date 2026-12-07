import MuThree.MixedHom
import Std.Internal.Rat

/-! Lemma 2C.3. Robert 3.20–3.23 resolve the rational composite as a
sum over orientations. An integral equality follows by testing on closed
foams, since integer closed evaluations inject into the rationals. -/
namespace MuThree.MixedHom

def evaluate (P : Presentation) (t : P.Test) : State P → Int :=
  Quotient.lift (fun x => pair P x t) (fun _ _ h => h t)

theorem separated (P : Presentation) (x y : State P)
    (h : ∀ t, evaluate P t x = evaluate P t y) : x=y := by
  induction x using Quotient.inductionOn with
  | _ a =>
    induction y using Quotient.inductionOn with
    | _ b => exact Quotient.sound h

theorem evaluate_scale (P : Presentation) (z : Int) (x : State P) (t : P.Test) :
    evaluate P t (scale P z x) = z * evaluate P t x := by
  induction x using Quotient.inductionOn with
  | _ a => exact pair_dilate P z a t

def rationalize (z : Int) : Std.Internal.Rat := z

theorem rationalize_faithful {a b : Int} (h : rationalize a = rationalize b) : a=b :=
  congrArg Std.Internal.Rat.num h

theorem red_terms (orientations : List α) (fit : α → Bool) (v : Int) :
    (orientations.map (fun o => if fit o then v else 0)).sum =
      ((orientations.filter fit).length:Int)*v := by
  induction orientations with
  | nil => simp
  | cons a os ih =>
    cases e : fit a <;> simp [e,ih,Int.add_mul,Int.add_comm]

/-- Only the rational local resolution is used here. The integer unit is the
identity cylinder in the state group of the reduced web. No full-pairing
or primitivity assumption is involved. -/
theorem integral_red_count (P : Presentation) (composite cylinder : State P)
    (orientations : List α) (fitting : α → Bool) (negative : Bool)
    (resolution : ∀ t, rationalize (evaluate P t composite) =
      rationalize ((orientations.map (fun o => if fitting o then
        (if negative then -1 else 1) * evaluate P t cylinder else 0)).sum)) :
    composite = scale P ((if negative then -1 else 1)*((orientations.filter fitting).length:Int)) cylinder := by
  apply separated
  intro t
  have e := rationalize_faithful (resolution t)
  rw [red_terms] at e
  rw [e,evaluate_scale,←Int.mul_assoc,Int.mul_comm ((orientations.filter fitting).length:Int)]

end MuThree.MixedHom
