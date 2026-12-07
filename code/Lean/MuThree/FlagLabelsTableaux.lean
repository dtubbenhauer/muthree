import MuThree.FlagLabels

/-! Lemma 4B.1 and the aligned matching in Lemma 4D.1. A row index in the
flag tableau is a column of the signed rectangle read right to left. In the
pairing calculation the variable u is a zero-based letter position; numerical
entries in the standard tableau are one-based. -/
namespace MuThree.FlagLabels

open WebMu.Revised.RSKBumping

/-- Reflect the high letters into the low alphabet, preserving increasing order. -/
def rawRows (recording : Bool) (r : Nat) (cols : List (List Nat)) : List (List Nat) :=
  ((cols.reverse.map fun col =>
    (List.range' 1 r).filter (fun j => if recording then (2*r+1-j) ∈ col else j ∉ col)).filter
    (fun row => !row.isEmpty))

/-- Number of occurrences of letter u+1 in the first h strictly increasing rows. -/
def onLetter (rows : List (List Nat)) (h u : Nat) : Nat :=
  ((rows.take h).filter (fun row => u+1 ∈ row)).length

def previous (rows : List (List Nat)) : Nat → Nat
  | 0 => 0
  | u+1 => previous rows u + onLetter rows rows.length u

/-- Rank among all boxes, ordering by entry and then by row from top to bottom. -/
def standardized (rows : List (List Nat)) : List (List Nat) :=
  rows.zipIdx.map (fun (row,i) => row.map (fun j =>
    previous rows (j-1) + onLetter rows (i+1) (j-1)))

theorem at_most_rows (side : Bool) (r : Nat) (cols : List (List Nat)) :
    (standardized (rawRows side r cols)).length ≤ cols.length := by
  simp only [standardized,List.length_map,List.length_zipIdx]
  unfold rawRows
  apply Nat.le_trans (List.length_filter_le _ _)
  simp

/-- Schensted's decreasing-subsequence theorem, stated uniformly on permutation
words, is the literature input needed to turn the proved row bound into 4321
avoidance. A strictly decreasing subword is not required to be contiguous. -/
def LongestDecreasingBound (w : List Nat) (d : Nat) : Prop :=
  ∀ (v : List Nat), v.Sublist w → v.Pairwise (·>·) → v.length ≤ d

structure SchenstedReference : Prop where
  bound : ∀ (w : List Nat), w.Nodup → LongestDecreasingBound w (insertion w).length

theorem avoids_from_flag_arrays (S : SchenstedReference) (w : List Nat) (r : Nat)
    (cols : List (List Nat)) (hw : w.Nodup)
    (identification : insertion w = standardized (rawRows false r cols)) :
    LongestDecreasingBound w cols.length := by
  intro v hv hd
  have h := S.bound w hw v hv hd
  rw [identification] at h
  exact Nat.le_trans h (at_most_rows false r cols)

def width (negFirst : Bool) : Nat := if negFirst then 1 else 2

/-- The signed tableau of an aligned tuple of cup pairs. In pair i its three
entries from left to right are (odd,odd,even) or (odd,even,even). Counting
columns from the right, the first `width` of them contain the even label.
The boolean sign list is extended past its length only for total indexing. -/
def containsLetter (signAt : Nat → Bool) (row : Fin 3) (u : Nat) : Bool :=
  if u%2=1 then decide (row.val < width (signAt (u/2)))
  else decide (width (signAt (u/2)) ≤ row.val)

def boxAt (side : Bool) (r : Nat) (signAt : Nat → Bool) (row : Fin 3) (u : Nat) : Bool :=
  if side then containsLetter signAt row (2*r-1-u) else !containsLetter signAt row u

def blockWidth (side : Bool) (r : Nat) (signAt : Nat → Bool) (j : Nat) :=
  width (signAt (if side then r-1-j else j))

theorem box_even (s : Bool) (r : Nat) (b : Nat → Bool) (i : Fin 3) (j : Nat)
    (hj : 2*j < r) :
    boxAt s r b i (2*j) = decide (i.val < blockWidth s r b j) := by
  cases s
  · by_cases h : i.val < width (b j) <;> simp [boxAt,containsLetter,blockWidth,h,show (width (b j) ≤ i.val) ↔ ¬i.val<width (b j) by omega]
  · have ha : (2*r-1-2*j)%2=1 := by omega
    have hb : (2*r-1-2*j)/2=r-1-j := by omega
    simp [boxAt,containsLetter,blockWidth,ha,hb]

theorem box_odd (s : Bool) (r : Nat) (b : Nat → Bool) (i : Fin 3) (j : Nat)
    (hj : 2*j+1 < r) :
    boxAt s r b i (2*j+1) = decide (blockWidth s r b j ≤ i.val) := by
  cases s
  · have ha : (2*j+1)%2=1 := by omega
    have hb : (2*j+1)/2=j := by omega
    by_cases h : i.val < width (b j) <;> simp [boxAt,containsLetter,blockWidth,ha,hb,h,show (width (b j) ≤ i.val) ↔ ¬i.val<width (b j) by omega]
  · have ha : (2*r-1-(2*j+1))%2=0 := by omega
    have hb : (2*r-1-(2*j+1))/2=r-1-j := by omega
    simp [boxAt,containsLetter,blockWidth,ha,hb]

/-- Include only rows above (or equal to) row h for a fixed letter.
For h=3 this is the count in all three rows. -/
def rowCount (f : Fin 3 → Bool) (h : Nat) : Nat :=
  ((List.finRange 3).filter (fun i => i.val < h && f i)).length

def rankBefore (f : Nat → Fin 3 → Bool) : Nat → Nat
  | 0 => 0
  | j+1 => rankBefore f j + rowCount (f j) 3

def flagRank (s : Bool) (r : Nat) (b : Nat → Bool) (i : Fin 3) (u : Nat) : Nat :=
  let f := fun j i => boxAt s r b i j
  rankBefore f u + rowCount (f u) (i.val+1)

private theorem partition_count (m : Bool) :
    rowCount (fun i => decide (i.val < width m)) 3 +
    rowCount (fun i => decide (width m ≤ i.val)) 3 = 3 := by
  cases m <;> decide

theorem complete_pairs_before (s : Bool) (r : Nat) (b : Nat → Bool) (j : Nat) (h : 2*j ≤ r) :
    rankBefore (fun u i => boxAt s r b i u) (2*j) = 3*j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hb : 2*j+1 < r := by omega
    have h0 := funext (fun i => box_even s r b i j (by omega))
    have h1 := funext (fun i => box_odd s r b i j hb)
    rw [Nat.mul_succ,rankBefore,rankBefore,ih (by omega),h0,h1,Nat.add_assoc]
    rw [show rowCount (fun i : Fin 3 => decide (i.val < blockWidth s r b j)) 3 +
        rowCount (fun i : Fin 3 => decide (blockWidth s r b j ≤ i.val)) 3 = 3 from partition_count _]
    omega

private theorem tie_even (m : Bool) (i : Fin 3) (h : i.val < width m) :
    rowCount (fun j => decide (j.val < width m)) (i.val+1) = i.val+1 := by
  revert m i; decide

private theorem tie_odd (m : Bool) (i : Fin 3) (h : width m ≤ i.val) :
    rowCount (fun j => decide (j.val < width m)) 3 +
      rowCount (fun j => decide (width m ≤ j.val)) (i.val+1) = i.val+1 := by
  revert m i; decide

/-- The numerical entry produced by ordering cells by raw letter and breaking
ties top to bottom. This follows from the low complement/high reflection
membership tests, for either side and all choices of pair orientations. -/
theorem standard_rank (s : Bool) (r : Nat) (b : Nat → Bool) (i : Fin 3)
    (u : Nat) (hu : u<r) (present : boxAt s r b i u = true) :
    flagRank s r b i u = 3*(u/2)+i.val+1 := by
  let j := u/2
  by_cases parity : u%2=0
  · have eq : u=2*j := by dsimp [j]; omega
    have hj : 2*j<r := by omega
    have h := box_even s r b i j hj
    rw [←eq,present] at h
    have hi : i.val < blockWidth s r b j := of_decide_eq_true h.symm
    change rankBefore _ u + _ = 3*j+i.val+1
    rw [eq,complete_pairs_before s r b j (by omega)]
    simp only
    rw [funext (fun t => box_even s r b t j hj)]
    unfold blockWidth at hi ⊢; rw [tie_even _ i hi]; omega
  · have eq : u=2*j+1 := by dsimp [j]; omega
    have hj : 2*j+1<r := by omega
    have h := box_odd s r b i j hj
    rw [←eq,present] at h
    have hi : blockWidth s r b j ≤ i.val := of_decide_eq_true h.symm
    change rankBefore _ u + _ = 3*j+i.val+1
    rw [eq,rankBefore,complete_pairs_before s r b j (by omega),
      funext (fun t => box_even s r b t j (by omega))]
    simp only
    rw [funext (fun t => box_odd s r b t j hj),Nat.add_assoc]
    unfold blockWidth at hi ⊢; rw [tie_odd _ i hi]; omega

end MuThree.FlagLabels
