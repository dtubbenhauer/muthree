import MuThree.AffineCharge
import MuThree.AffineGreedy

namespace MuThree.Affine

/-- Length of tableau row j+1 after processing i letters, padded with zero. -/
def rowLength (m : Nat) (w : RoundingWalks) (i j : Nat) : Int :=
  if j<i then entry m w i j else 0

private theorem prefixBoxes_succ (m : Nat) (w : RoundingWalks) (i j : Nat) :
    prefixBoxes m w i (j+1) = prefixBoxes m w i j + rowLength m w i j := by
  by_cases inside : j<i
  · simp [prefixBoxes,rowLength,inside,Nat.min_eq_left (show j+1≤i by omega),
      Nat.min_eq_left (show j≤i by omega),rowSum]
  · simp [prefixBoxes,rowLength,inside,Nat.min_eq_right (show i≤j by omega),
      Nat.min_eq_right (show i≤j+1 by omega)]

theorem row_grows (m : Nat) (hm : 2≤m) (w : RoundingWalks) {i j : Nat} (hi : i<2*m+1) :
    rowLength m w i j ≤ rowLength m w (i+1) j := by
  by_cases inside : j<i
  · simpa [rowLength,inside,show j<i+1 by omega] using (interlaces m w inside).1
  · by_cases next : j<i+1
    · simpa [rowLength,inside,next] using nonnegative m hm w next (by omega)
    · simp [rowLength,inside,next]

/-- One-based tableau row numbers of letter i in the first k rows. -/
def occurrences (m : Nat) (w : RoundingWalks) (i : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => occurrences m w i k ++
    List.replicate (rowLength m w i k - rowLength m w (i-1) k).toNat (k+1)

theorem occurrence_prefix (m : Nat) (hm : 2≤m) (w : RoundingWalks) {i : Nat}
    (hi : 0<i) (ht : i≤2*m+1) (k r : Nat) :
    (((occurrences m w i k).countP (fun v => v ≤ r)) : Int) = letterCount m w i (min k r) := by
  induction k with
  | zero => simp [occurrences,letterCount,prefixBoxes,rowSum]
  | succ k ih =>
    simp only [occurrences,List.countP_append,List.countP_replicate,Int.natCast_add,ih]
    by_cases includeRow : k+1≤r
    · have h₁ := prefixBoxes_succ m w i k
      have h₂ := prefixBoxes_succ m w (i-1) k
      have hg := row_grows m hm w (i:=i-1) (j:=k) (by omega)
      have e : i-1+1=i := by omega
      rw [e] at hg
      have height := Int.toNat_of_nonneg (Int.sub_nonneg_of_le hg)
      simp [includeRow,Nat.min_eq_left (show k≤r by omega),Nat.min_eq_left includeRow,
        letterCount] at *
      omega
    · simp [includeRow,Nat.min_eq_right (show r≤k by omega),Nat.min_eq_right (show r≤k+1 by omega)]

theorem occurrence_length (m : Nat) (hm : 2≤m) (w : RoundingWalks) {i : Nat}
    (hi : 0<i) (ht : i≤2*m+1) : (occurrences m w i (2*m+1)).length = m-1 := by
  have hprefix := occurrence_prefix m hm w hi ht (2*m+1) (2*m+1)
  have bounded (k : Nat) : ∀ v ∈ occurrences m w i k, v ≤ k := by
    induction k with
    | zero => simp [occurrences]
    | succ k ih =>
      intro v hv
      simp only [occurrences,List.mem_append,List.mem_replicate] at hv
      rcases hv with h | h
      · have := ih v h
        omega
      · omega
  have counts := (List.countP_eq_length (p:=fun v : Nat => decide (v≤2*m+1)) (l:=occurrences m w i (2*m+1))).mpr
    (fun v hv => by simp [bounded _ v hv] )
  rw [counts] at hprefix
  simp [letterCount,prefixBoxes,Nat.min_eq_right ht,Nat.min_eq_right (show i-1≤2*m+1 by omega),
    row_weight] at hprefix
  cases i with
  | zero => omega
  | succ i => simp at hprefix; grind

private theorem target_histogram (r : Nat) (xs : Matches) :
    targetPrefix r xs = (xs.map Prod.snd).countP (fun v => v≤r) := by
  induction xs with
  | nil => rfl
  | cons v xs ih => simp [targetPrefix,List.countP_cons,ih,Nat.add_comm]

private theorem source_histogram (r : Nat) (xs : Matches) :
    sourceBefore r xs = (xs.map Prod.fst).countP (fun v => v<r) := by
  induction xs with
  | nil => rfl
  | cons v xs ih => simp [sourceBefore,List.countP_cons,ih,Nat.add_comm]

/-- A step of the right-to-left cyclic charge scan, retaining the order
in which this scan encounters occurrences of its current letter. -/
structure ChargeStep (m : Nat) (w : RoundingWalks) (i : Nat) where
  pairs : Matches
  scan : greedy pairs
  sources : (pairs.map Prod.fst).Perm (occurrences m w i (2*m+1))
  targets : (pairs.map Prod.snd).Perm (occurrences m w (i+1) (2*m+1))

theorem chargeStep_exists (m : Nat) (hm : 2≤m) (w : RoundingWalks) {i : Nat}
    (hi : 0<i) (ht : i<2*m+1) (encounter : List Nat)
    (order : encounter.Perm (occurrences m w i (2*m+1))) :
    ∃ s : ChargeStep m w i, s.pairs.map Prod.fst = encounter := by
  have l := order.length_eq
  rw [occurrence_length m hm w hi (by omega)] at l
  obtain ⟨pairs,hg,hs,hd⟩ := greedy_exists encounter (occurrences m w (i+1) (2*m+1))
    (by rw [occurrence_length m hm w (by omega) (by omega)]; exact l)
  exact ⟨⟨pairs,hg,hs ▸ order,hd⟩,hs⟩

private theorem padded_letter (m : Nat) (w : RoundingWalks) {i : Nat} (ht : i≤2*m+1) (r : Nat) :
    letterCount m w i (min (2*m+1) r) = letterCount m w i r := by
  unfold letterCount prefixBoxes
  congr 2 <;> omega

theorem scan_deficit (m : Nat) (hm : 2≤m) (w : RoundingWalks) {i : Nat}
    (hi : 0<i) (ht : i<2*m+1) (s : ChargeStep m w i) (r : Nat) :
    matchDeficit s.pairs r = deficit m w i r := by
  have target := List.Perm.countP_eq (fun v => v≤r) s.targets
  have source := List.Perm.countP_eq (fun v => v<r) s.sources
  rw [matchDeficit,target_histogram,source_histogram,target,source]
  have targets := occurrence_prefix m hm w (i:=i+1) (by omega) (by omega) (2*m+1) r
  rw [padded_letter m w (by omega) r] at targets
  rw [targets,deficit]
  cases r with
  | zero => simp [letterCount,prefixBoxes,rowSum]
  | succ r =>
    have sources := occurrence_prefix m hm w hi (by omega) (2*m+1) r
    rw [padded_letter m w (by omega) r] at sources
    have same := List.countP_congr (l:=occurrences m w i (2*m+1))
      (p:=fun v => decide (v<r+1)) (q:=fun v => decide (v≤r)) (by intro v _; simp; omega)
    simp [same,sources]

/-- Every charge step uses at most h wraps, uniformly over the encounter
order in the preceding charge subwords. -/
theorem step_wrap_bound (m h : Nat) (hm : 2≤m) (hh : 1≤h) (w : RoundingWalks)
    (bound : ∀ i ≤ 2*m+1, ∀ r ≤ i, -(h : Int) ≤ w.height i r ∧ w.height i r ≤ h)
    {i : Nat} (hi : 0<i) (ht : i<2*m+1) (s : ChargeStep m w i) : wraps s.pairs ≤ h := by
  obtain ⟨r,hr⟩ := greedy_wraps_attained _ s.scan
  rw [scan_deficit m hm w hi ht s r] at hr
  have hd := bounded_deficit m h w hh bound (i:=i) (r:=r) hi ht
  omega

end MuThree.Affine
