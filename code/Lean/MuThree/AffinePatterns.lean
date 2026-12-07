import Std

namespace MuThree.Affine

/-! The Gelfand--Tsetlin construction in §7C. Rows and columns are numbered
from 1. Heights are twice the cumulative rounding errors. Only the input
walk conditions are imposed. Interlacing and the shape and weight of the
resulting pattern are conclusions. -/

structure RoundingWalks where
  height : Nat → Nat → Int
  start : ∀ i, height i 0 = 0
  finish : ∀ i, height i i = 0
  flat : ∀ i, i % 2 = 1 → ∀ r, height i r = 0
  step : ∀ i, i % 2 = 0 → ∀ r < i,
    height i (r+1) - height i r = 1 ∨ height i (r+1) - height i r = -1
  first : ∀ i, 2 ≤ i → i % 2 = 0 → height i 1 = 1
  second : ∀ i, 2 ≤ i → i % 2 = 0 → height i 2 = 0
  penult : ∀ i, 2 ≤ i → i % 2 = 0 → height i (i-1) = 1
  antepenult : ∀ i, 2 ≤ i → i % 2 = 0 → height i (i-2) = 0

def rounding (w : RoundingWalks) (i r : Nat) := w.height i (r+1) - w.height i r

def corner (i r : Nat) : Int := if 0 < r ∧ r < i then -2 else 0

/-- Twice the sum of the first r entries of row i, for r ≤ i. -/
def prefix₂ (m : Nat) (w : RoundingWalks) (i r : Nat) : Int :=
  (r : Int) * (2*(m : Int) + 1 + i - r - 3) + corner i r + w.height i r

/-- Column r+1 in row i. -/
def entry (m : Nat) (w : RoundingWalks) (i r : Nat) : Int :=
  (prefix₂ m w i (r+1) - prefix₂ m w i r) / 2

private theorem increment (m : Nat) (w : RoundingWalks) (i r : Nat) :
    prefix₂ m w i (r+1) - prefix₂ m w i r =
      (2*(m : Int)+1+i-2*(r+1)-2) + (corner i (r+1)-corner i r) + rounding w i r := by
  simp [prefix₂, rounding, Int.natCast_add]
  grind

private theorem rounding_constraints (w : RoundingWalks) {i r : Nat} (hr : r < i) :
    (i % 2 = 1 → rounding w i r = 0) ∧
    (i % 2 = 0 → rounding w i r = 1 ∨ rounding w i r = -1) ∧
    (i % 2 = 0 → (r = 0 ∨ r+2 = i) → rounding w i r = 1) ∧
    (i % 2 = 0 → (r = 1 ∨ r+1 = i) → rounding w i r = -1) := by
  have evenSize (h : i % 2 = 0) : 2 ≤ i := by omega
  refine ⟨fun h => by simp [rounding,w.flat i h], fun h => w.step i h r hr, ?_, ?_⟩
  · intro h e
    rcases e with rfl | e
    · simp [rounding,w.first i (evenSize h) h,w.start]
    · have a := w.antepenult i (evenSize h) h
      have b := w.penult i (evenSize h) h
      have x : i-2 = r := by omega
      have y : i-1 = r+1 := by omega
      simp_all [rounding]
  · intro h e
    rcases e with rfl | e
    · simp [rounding,w.first i (evenSize h) h,w.second i (evenSize h) h]
    · have b := w.penult i (evenSize h) h
      have x : i-1 = r := by omega
      rw [x] at b
      simp [rounding,e,b,w.finish]

private theorem exact_half (m : Nat) (w : RoundingWalks) {i r : Nat} (hr : r < i) :
    2 * entry m w i r = prefix₂ m w i (r+1) - prefix₂ m w i r := by
  obtain ⟨h₁,h₂,_,_⟩ := rounding_constraints w hr
  unfold entry
  rw [increment]
  simp only [corner]
  split <;> split <;> omega

private def low (i r : Nat) : Int :=
  if i % 2 = 1 then 0 else if r = 0 ∨ r+2=i then 1 else -1

private def high (i r : Nat) : Int :=
  if i % 2 = 1 then 0 else if r = 1 ∨ r+1=i then -1 else 1

private theorem bounds (w : RoundingWalks) {i r : Nat} (h : r<i) :
    low i r ≤ rounding w i r ∧ rounding w i r ≤ high i r := by
  obtain ⟨odd,even,first,last⟩ := rounding_constraints w h
  by_cases ho : i % 2 = 1
  · simp [low,high,ho,odd ho]
  · have he : i % 2 = 0 := by omega
    specialize even he
    specialize first he
    specialize last he
    simp only [low,high,if_neg ho]
    split <;> split <;> omega

private def correction (i r : Nat) : Int :=
  if 1<i ∧ r=0 then -2 else if 1<i ∧ r+1=i then 2 else 0

private theorem correction_eq {i r : Nat} (h : r<i) :
    corner i (r+1) - corner i r = correction i r := by
  simp only [corner,correction]
  repeat' split <;> omega

private theorem left_bounds {i r : Nat} (h : r<i) :
    correction i r + high i r ≤ 1 + correction (i+1) r + low (i+1) r := by
  simp only [correction,high,low]
  repeat' split <;> omega

private theorem right_bounds {i r : Nat} (h : r<i) :
    correction (i+1) (r+1) + high (i+1) (r+1) ≤ 1 + correction i r + low i r := by
  simp only [correction,high,low]
  repeat' split <;> omega

/-- Interlacing between every pair of consecutive rows, including the
special row (m-1,m-1) and the endpoint choices. -/
theorem interlaces (m : Nat) (w : RoundingWalks) {i r : Nat} (hr : r < i) :
    entry m w i r ≤ entry m w (i+1) r ∧ entry m w (i+1) (r+1) ≤ entry m w i r := by
  have hr' : r < i+1 := by omega
  have hr'' : r+1 < i+1 := by omega
  have x := exact_half m w hr
  have y := exact_half m w hr'
  have z := exact_half m w hr''
  rw [increment] at x y z
  rw [correction_eq hr] at x
  rw [correction_eq hr'] at y
  rw [correction_eq hr''] at z
  have hx := bounds w hr
  have hy := bounds w hr'
  have hz := bounds w hr''
  have hl := left_bounds hr
  have hright := right_bounds hr
  simp only [Int.natCast_succ] at x y z
  omega

/-- Weight of each individual letter is m-1: completed row i has length
i(m-1) in ordinary (undoubled) boxes, as a sum of genuine entries. -/
def rowSum (m : Nat) (w : RoundingWalks) (i : Nat) : Nat → Int
  | 0 => 0
  | r+1 => rowSum m w i r + entry m w i r

theorem prefix_sum (m : Nat) (w : RoundingWalks) {i r : Nat} (hr : r ≤ i) :
    2 * rowSum m w i r = prefix₂ m w i r := by
  induction r with
  | zero => simp [rowSum,prefix₂,w.start,corner]
  | succ r ih =>
    have h := ih (by omega)
    have e := exact_half m w (r:=r) (i:=i) (by omega)
    simp only [rowSum]
    omega

theorem row_weight (m : Nat) (w : RoundingWalks) (i : Nat) :
    rowSum m w i i = (i : Int) * ((m : Int)-1) := by
  have h := prefix_sum m w (i:=i) (r:=i) (by omega)
  simp [prefix₂, corner,w.finish] at h
  grind

/-- The shifted weight λ+(m-1)^N of §7A at position r+1. -/
def shiftedShape (m r : Nat) : Int :=
  (m : Int) - r + ((m : Int) - 1)
    - (if r = 0 then 1 else 0) + (if r = 2*m then 1 else 0)

theorem final_row (m : Nat) (hm : 2 ≤ m) (w : RoundingWalks) {r : Nat} (hr : r ≤ 2*m) :
    entry m w (2*m+1) r = shiftedShape m r := by
  have h := exact_half m w (i:=2*m+1) (r:=r) (by omega)
  rw [increment] at h
  have flat := w.flat (2*m+1) (by omega)
  simp [rounding,flat,corner,shiftedShape] at *
  split at h <;> split at h <;> split <;> split <;> omega

/-- The unrestricted independently chosen middle pairs in the first family.
The bit at (i,r) selects the first rounding in the pair in columns r,r+1. -/
def pairedHeight (choice : Nat → Nat → Bool) (i r : Nat) : Int :=
  if i % 2 = 0 ∧ r % 2 = 1 then
    if r = 1 ∨ r+1 = i ∨ choice i r then 1 else -1
  else 0

def paired (choice : Nat → Nat → Bool) : RoundingWalks where
  height := pairedHeight choice
  start := by intro i; simp [pairedHeight]
  finish := by intro i; simp only [pairedHeight]; repeat' split <;> omega
  flat := by intro i hi r; simp [pairedHeight,show i%2≠0 by omega]
  step := by
    intro i hi r _
    simp only [pairedHeight,hi,true_and]
    repeat' split <;> omega
  first := by intro i _ he; simp [pairedHeight,he]
  second := by intro i _ he; simp [pairedHeight,he]
  penult := by intro i hi he; simp only [pairedHeight]; repeat' split <;> omega
  antepenult := by intro i hi he; simp only [pairedHeight]; repeat' split <;> omega

theorem height_determined (m : Nat) (w v : RoundingWalks) {i r : Nat} (hr : r ≤ i)
    (same : ∀ j < r, entry m w i j = entry m v i j) : w.height i r = v.height i r := by
  have hs : rowSum m w i r = rowSum m v i r := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [rowSum,rowSum,ih (by omega) (fun j hj => same j (by omega)),same r (by omega)]
  have a := prefix_sum m w hr
  have b := prefix_sum m v hr
  unfold prefix₂ at a b
  omega

/-- Each free bit can actually be read back from the output pattern. -/
theorem paired_injective_on_free (m : Nat) (a b : Nat → Nat → Bool) {i r : Nat}
    (even : i%2=0) (odd : r%2=1) (middle₁ : 1 < r) (middle₂ : r+1 < i)
    (same : ∀ j < r, entry m (paired a) i j = entry m (paired b) i j) :
    a i r = b i r := by
  have h := height_determined m (paired a) (paired b) (i:=i) (r:=r) (by omega) same
  simp [paired,pairedHeight,even,odd,show r≠1 by omega,show r+1≠i by omega] at h
  cases ha : a i r <;> cases hb : b i r <;> simp_all

private theorem lower_by_last (m : Nat) (w : RoundingWalks) {i r : Nat}
    (hr : r < i) (k : Nat) :
    entry m w (i+k) (r+k) ≤ entry m w i r := by
  induction k with
  | zero => simp
  | succ k ih =>
    exact Int.le_trans (interlaces m w (i:=i+k) (r:=r+k) (by omega)).2 ih

theorem nonnegative (m : Nat) (hm : 2 ≤ m) (w : RoundingWalks) {i r : Nat}
    (hr : r < i) (hi : i ≤ 2*m+1) : 0 ≤ entry m w i r := by
  have h := lower_by_last m w hr (2*m+1-i)
  have e : i + (2*m+1-i) = 2*m+1 := by omega
  rw [e,final_row m hm w (by omega)] at h
  simp only [shiftedShape] at h
  split at h <;> split at h <;> omega

theorem row_decreases (m : Nat) (w : RoundingWalks) {i r : Nat} (hr : r+1<i) :
    entry m w i (r+1) ≤ entry m w i r := by
  cases i with
  | zero => omega
  | succ n =>
    have rel := interlaces m w (i:=n) (r:=r) (by omega)
    omega

end MuThree.Affine
