import MuThree.AffineFamily

namespace MuThree.Affine

/-! The Gelfand--Tsetlin/semistandard-tableau dictionary for the patterns used
in §7C. The label of a box is the first shape containing it. Columns count
from one and rows from zero (the top row). -/
def isCell (m r c : Nat) : Prop :=
  r<2*m+1 ∧ 0<c ∧ (c : Int)≤shiftedShape m r

abbrev Cell (m : Nat) := { p : Nat × Nat // isCell m p.1 p.2 }

def locate (m : Nat) (w : RoundingWalks) (r c : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => if (c : Int) ≤ rowLength m w (n+1) r then locate m w r c n else n+2

def filling (m : Nat) (w : RoundingWalks) (x : Cell m) : Nat :=
  locate m w x.val.1 x.val.2 (2*m+1)

private theorem grows_between (m : Nat) (hm : 2≤m) (w : RoundingWalks) {i j : Nat}
    (start : i≤j) (endAt : j≤2*m+1) (r : Nat) : rowLength m w i r ≤ rowLength m w j r := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le start
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := ih (by omega) (by omega)
    exact Int.le_trans prev (row_grows m hm w (i:=i+k) (j:=r) (by omega))

private theorem locate_le_succ (m : Nat) (w : RoundingWalks) (r c n : Nat) :
    locate m w r c n ≤ n+1 := by
  induction n with
  | zero => simp [locate]
  | succ n ih => simp only [locate]; split <;> omega

/-- Each subshape is recovered from exactly the labels at most i. -/
theorem locate_iff (m : Nat) (hm : 2≤m) (w : RoundingWalks) (r : Nat) {c i n : Nat}
    (hc : 0<c) (hi : i≤n) (hn : n≤2*m+1) :
    locate m w r c n ≤ i ↔ (c : Int) ≤ rowLength m w i r := by
  induction n with
  | zero =>
    have e : i=0 := by omega
    simp [e,locate,rowLength]; omega
  | succ n ih =>
    rw [locate]
    split
    · rename_i present
      by_cases last : i=n+1
      · subst i
        exact ⟨fun _ => present,fun _ => locate_le_succ m w r c n⟩
      · exact ih (by omega) (by omega)
    · rename_i absent
      have g := grows_between m hm w hi hn r
      omega

private theorem final_length (m : Nat) (hm : 2≤m) (w : RoundingWalks) {r : Nat} (hr : r<2*m+1) :
    rowLength m w (2*m+1) r = shiftedShape m r := by
  simp [rowLength,hr,final_row m hm w (show r≤2*m by omega)]

theorem filling_range (m : Nat) (hm : 2≤m) (w : RoundingWalks) (x : Cell m) :
    1≤filling m w x ∧ filling m w x≤2*m+1 := by
  obtain ⟨⟨r,c⟩,hr,hc,hb⟩ := x
  change 0<c at hc
  change r < 2*m+1 at hr
  change (c:Int) ≤ shiftedShape m r at hb
  change 1≤locate m w r c (2*m+1) ∧ locate m w r c (2*m+1)≤2*m+1
  have at0 := locate_iff m hm w r (i:=0) hc (by omega) (show 2*m+1≤2*m+1 by omega)
  have atN := locate_iff m hm w r (i:=2*m+1) hc (by omega) (show 2*m+1≤2*m+1 by omega)
  rw [final_length m hm w hr] at atN
  simp [rowLength] at at0
  omega

theorem filling_rows (m : Nat) (hm : 2≤m) (w : RoundingWalks) (x y : Cell m)
    (same : x.val.1 = y.val.1) (before : x.val.2 ≤ y.val.2) :
    filling m w x ≤ filling m w y := by
  have cy := filling_range m hm w y
  have reached := (locate_iff m hm w y.val.1 (c:=y.val.2) (i:=filling m w y)
    y.property.2.1 cy.2 (Nat.le_refl _)).mp (Nat.le_refl _)
  have hits := locate_iff m hm w x.val.1 (c:=x.val.2) (i:=filling m w y)
    x.property.2.1 cy.2 (Nat.le_refl _)
  apply hits.mpr
  rw [same]
  omega

private theorem lower_row (m : Nat) (w : RoundingWalks) (i r : Nat) :
    rowLength m w (i+1) (r+1) ≤ rowLength m w i r := by
  by_cases inside : r<i
  · simpa [rowLength,inside,show r+1<i+1 by omega] using (interlaces m w inside).2
  · simp [rowLength,inside,show ¬r+1<i+1 by omega]

theorem filling_columns (m : Nat) (hm : 2≤m) (w : RoundingWalks) (x y : Cell m)
    (below : y.val.1=x.val.1+1) (same : x.val.2=y.val.2) :
    filling m w x < filling m w y := by
  have cy := filling_range m hm w y
  have reached := (locate_iff m hm w y.val.1 (c:=y.val.2) (i:=filling m w y)
    y.property.2.1 cy.2 (Nat.le_refl _)).mp (Nat.le_refl _)
  have g := lower_row m w (filling m w y-1) x.val.1
  rw [show filling m w y-1+1=filling m w y by omega,←below] at g
  have hits := (locate_iff m hm w x.val.1 (c:=x.val.2) (i:=filling m w y-1)
    x.property.2.1 (by omega) (Nat.le_refl _)).mpr (by rw [same]; omega)
  change filling m w x ≤ filling m w y-1 at hits
  omega

/-- The actual boxes in row r bearing letter i are the integer interval
counted by the occurrence list in AffineTableau. -/
theorem filling_letter (m : Nat) (hm : 2≤m) (w : RoundingWalks) (x : Cell m) {i : Nat}
    (hi : 1≤i) (ht : i≤2*m+1) : filling m w x = i ↔
    rowLength m w (i-1) x.val.1 < (x.val.2 : Int) ∧ (x.val.2 : Int) ≤ rowLength m w i x.val.1 := by
  have h := locate_iff m hm w x.val.1 x.property.2.1 ht (Nat.le_refl _)
  have p := locate_iff m hm w x.val.1 (i:=i-1) x.property.2.1 (by omega) (Nat.le_refl _)
  change (filling m w x ≤ i ↔ _) at h
  change (filling m w x ≤ i-1 ↔ _) at p
  omega

private theorem length_nonneg (m : Nat) (hm : 2≤m) (w : RoundingWalks) {i r : Nat}
    (hi : i≤2*m+1) : 0 ≤ rowLength m w i r := by
  unfold rowLength
  split
  · exact nonnegative m hm w ‹_› hi
  · omega

private theorem recovered_le (m : Nat) (hm : 2≤m) (w v : RoundingWalks) {i r : Nat}
    (hi : i≤2*m+1) (hr : r<i) (same : filling m w = filling m v) :
    rowLength m w i r ≤ rowLength m v i r := by
  have nw := length_nonneg m hm w (i:=i) (r:=r) hi
  have nv := length_nonneg m hm v (i:=i) (r:=r) hi
  by_cases pos : 0 < rowLength m w i r
  · let c := (rowLength m w i r).toNat
    have eqc : (c : Int) = rowLength m w i r := Int.toNat_of_nonneg nw
    have hw := grows_between m hm w hi (Nat.le_refl _) r
    rw [final_length m hm w (by omega)] at hw
    let x : Cell m := ⟨(r,c),by change r<2*m+1 ∧ 0<c ∧ (c:Int) ≤ shiftedShape m r; exact ⟨by omega,by omega,by omega⟩⟩
    have p := (locate_iff m hm w r (c:=c) (i:=i) (by omega) hi (Nat.le_refl _)).mpr (by omega)
    change filling m w x ≤ i at p
    rw [same] at p
    have q := (locate_iff m hm v r (c:=c) (i:=i) (by omega) hi (Nat.le_refl _)).mp p
    omega
  · omega

/-- Identical fillings on the actual Young diagram recover identical GT
patterns; no values at non-cells are used to distinguish tableaux. -/
theorem filling_recovers (m : Nat) (hm : 2≤m) (w v : RoundingWalks)
    (same : filling m w = filling m v) : entriesOf m w = entriesOf m v := by
  funext i r
  have t : i.val≤2*m+1 := by have := i.isLt; omega
  have h := recovered_le m hm w v t r.isLt same
  have j := recovered_le m hm v w t r.isLt same.symm
  simpa [entriesOf,rowLength,r.isLt] using Int.le_antisymm h j

def topFillings (m : Nat) : List (Cell m → Nat) :=
  (bitWords (triangular (m-3))).map fun bits => filling m (topWalk m bits)

theorem distinct_top_fillings (m : Nat) (hm : 2≤m) :
    (topFillings m).length = 2^triangular (m-3) ∧ (topFillings m).Nodup := by
  refine ⟨by simp [topFillings,bitWords_length],?_⟩
  apply List.pairwise_map.mpr
  exact (bitWords_nodup _).imp fun ne h => ne (top_entries_injective m _ _ (filling_recovers m hm _ _ h))

end MuThree.Affine
