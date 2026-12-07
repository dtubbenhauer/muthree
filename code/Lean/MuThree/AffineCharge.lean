import MuThree.AffinePatterns

namespace MuThree.Affine

/-- Boxes in the first r tableau rows whose letter is at most i. -/
def prefixBoxes (m : Nat) (w : RoundingWalks) (i r : Nat) : Int :=
  rowSum m w i (min r i)

/-- Multiplicity of letter i in the first r tableau rows, for i ≥ 1. -/
def letterCount (m : Nat) (w : RoundingWalks) (i r : Nat) : Int :=
  prefixBoxes m w i r - prefixBoxes m w (i-1) r

/-- Deficit of non-wrapping partners at the cut after tableau row r,
for the transition i→i+1 in the charge reading word. -/
def deficit (m : Nat) (w : RoundingWalks) (i r : Nat) : Int :=
  letterCount m w (i+1) r - letterCount m w i (r-1)

private theorem prefix_inside (m : Nat) (w : RoundingWalks) {i r : Nat} (hr : r≤i) :
    2 * prefixBoxes m w i r = prefix₂ m w i r := by
  simpa [prefixBoxes,Nat.min_eq_left hr] using prefix_sum m w hr

private theorem prefix_outside (m : Nat) (w : RoundingWalks) {i r : Nat} (hr : i≤r) :
    prefixBoxes m w i r = (i : Int) * ((m : Int)-1) := by
  simpa [prefixBoxes,Nat.min_eq_right hr] using row_weight m w i

theorem deficit_outside (m : Nat) (w : RoundingWalks) {i r : Nat} (hi : 0<i) (hr : i<r) :
    deficit m w i r = 0 := by
  unfold deficit letterCount
  simp only [Nat.add_sub_cancel]
  rw [prefix_outside _ _ (by omega),prefix_outside _ _ (by omega),
      prefix_outside _ _ (by omega),prefix_outside _ _ (by omega)]
  cases i <;> simp_all <;> grind

/-- Four prefix sums give the doubled deficit exactly. The unrounded
quadratic part contributes one. -/
theorem deficit_formula (m : Nat) (w : RoundingWalks) {i r : Nat} (hr : r≤i) :
    2 * deficit m w (i+1) (r+1) =
      1 + (corner (i+2) (r+1) - corner (i+1) (r+1) - corner (i+1) r + corner i r)
        + (w.height (i+2) (r+1) - w.height (i+1) (r+1) - w.height (i+1) r + w.height i r) := by
  have h₁ := prefix_inside m w (i:=i+2) (r:=r+1) (by omega)
  have h₂ := prefix_inside m w (i:=i+1) (r:=r+1) (by omega)
  have h₃ := prefix_inside m w (i:=i+1) (r:=r) (by omega)
  have h₄ := prefix_inside m w hr
  unfold deficit letterCount
  simp only [Nat.succ_sub_one] at *
  unfold prefix₂ at h₁ h₂ h₃ h₄
  simp only [Int.natCast_add,Int.cast_ofNat_Int] at *
  grind

private theorem corner_deficit {i r : Nat} (hr : r≤i) :
    corner (i+2) (r+1) - corner (i+1) (r+1) - corner (i+1) r + corner i r ≤ 0 := by
  simp only [corner]
  repeat' split <;> omega

theorem height_parity (w : RoundingWalks) {i r : Nat} (hi : i%2=0) (hr : r≤i) :
    w.height i r % 2 = (r : Int) % 2 := by
  induction r with
  | zero => simp [w.start]
  | succ r ih =>
    have prev := ih (by omega)
    have next := w.step i hi r (by omega)
    simp only [Int.natCast_succ]
    omega

/-- Uniform bound on every actual tableau prefix deficit of every bounded
walk in §7C. It holds also beyond the drawn triangle, using padded rows. -/
theorem bounded_deficit (m h : Nat) (w : RoundingWalks) (hh : 1≤h)
    (bound : ∀ i ≤ 2*m+1, ∀ r ≤ i, -(h : Int) ≤ w.height i r ∧ w.height i r ≤ h)
    {i r : Nat} (hi : 0<i) (hN : i<2*m+1) : deficit m w i r ≤ h := by
  by_cases hout : i<r
  · rw [deficit_outside m w hi hout]; omega
  cases i with
  | zero => omega
  | succ i =>
    cases r with
    | zero => simp [deficit,letterCount,prefixBoxes,rowSum]
    | succ r =>
      have hri : r≤i := by omega
      have D := deficit_formula m w hri
      have C := corner_deficit hri
      have a := bound (i+2) (by omega) (r+1) (by omega)
      have b := bound (i+1) (by omega) (r+1) (by omega)
      have c := bound (i+1) (by omega) r (by omega)
      have e := bound i (by omega) r (by omega)
      by_cases parity : (i+1)%2 = 0
      · have f := w.flat i (by omega) r
        have g := w.flat (i+2) (by omega) (r+1)
        have step := w.step (i+1) parity r (by omega)
        omega
      · have f := w.flat (i+1) (by omega) r
        have g := w.flat (i+1) (by omega) (r+1)
        have p := height_parity w (i:=i+2) (r:=r+1) (by omega) (by omega)
        have q := height_parity w (i:=i) (r:=r) (by omega) (by omega)
        simp only [Int.natCast_succ] at p
        omega

end MuThree.Affine
