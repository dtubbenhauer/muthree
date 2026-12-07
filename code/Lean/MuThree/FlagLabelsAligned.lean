import MuThree.FlagLabelsTableaux

/-! Construct *both* standardized flag tableaux from the three literal signed
columns of the adjacent matching. Indices i=0,1,2 read the signed rectangle
from the right. One-based letters are used in the rectangle and both arrays. -/
namespace MuThree.FlagLabels

def signedColumn (r : Nat) (b : Nat → Bool) (i : Fin 3) :=
  (List.range' 1 (2*r)).filter (fun j => containsLetter b i (j-1))

def signedColumns (r : Nat) (b : Nat → Bool) :=
  ((List.finRange 3).map (signedColumn r b)).reverse

def cutRow (s : Bool) (r : Nat) (b : Nat → Bool) (i : Fin 3) (n : Nat) :=
  (List.range' 1 n).filter (fun j => boxAt s r b i (j-1))

private theorem bounded_letter {u r : Nat} : u+1 ∈ List.range' 1 r ↔ u<r := by
  rw [List.mem_range']; constructor
  · rintro ⟨i,hi,he⟩; omega
  · intro h; exact ⟨u,h,by omega⟩

theorem mem_cutRow (s : Bool) (r : Nat) (b : Nat → Bool) (i : Fin 3) (n u : Nat) :
    u+1 ∈ cutRow s r b i n ↔ u<n ∧ boxAt s r b i u=true := by
  simp only [cutRow,List.mem_filter,bounded_letter,Nat.add_sub_cancel]

theorem mem_signedColumn (r : Nat) (b : Nat → Bool) (i : Fin 3) (u : Nat) :
    u+1 ∈ signedColumn r b i ↔ u<2*r ∧ containsLetter b i u=true := by
  simp only [signedColumn,List.mem_filter,bounded_letter,Nat.add_sub_cancel]

private theorem selectedRow (s : Bool) (r : Nat) (b : Nat → Bool) (i : Fin 3) :
    (List.range' 1 r).filter (fun j => if s then decide (2*r+1-j ∈ signedColumn r b i)
      else decide (j ∉ signedColumn r b i)) = cutRow s r b i r := by
  apply List.filter_congr
  intro j hj
  rcases List.mem_range'.mp hj with ⟨u,hu,rfl⟩
  rw [show 1+1*u=u+1 by omega]
  cases s
  · simp [boxAt,mem_signedColumn,show u<2*r by omega]
  · have ha : 2*r+1-(u+1)=(2*r-1-u)+1 := by omega
    simp [boxAt,ha,mem_signedColumn,show 2*r-1-u<2*r by omega]

private theorem row_nonempty (s : Bool) (r : Nat) (b : Nat → Bool) (i : Fin 3) (hr : 2≤r) :
    (cutRow s r b i r).isEmpty=false := by
  have h0 := box_even s r b i 0 (by omega)
  have h1 := box_odd s r b i 0 (by omega)
  by_cases h : i.val < blockWidth s r b 0
  · have hmem := (mem_cutRow s r b i r 0).mpr ⟨by omega,by simpa [h] using h0⟩
    cases he : cutRow s r b i r <;> simp_all
  · have hh : blockWidth s r b 0 ≤ i.val := by omega
    have hmem := (mem_cutRow s r b i r 1).mpr ⟨by omega,by simpa [hh] using h1⟩
    cases he : cutRow s r b i r <;> simp_all

def cutRows (s : Bool) (r : Nat) (b : Nat → Bool) :=
  (List.finRange 3).map (fun i => cutRow s r b i r)

theorem actual_rawRows (s : Bool) (r : Nat) (b : Nat → Bool) (hr : 2≤r) :
    rawRows s r (signedColumns r b) = cutRows s r b := by
  unfold rawRows signedColumns cutRows
  rw [List.reverse_reverse,List.map_map]
  have hm :
      (List.finRange 3).map (fun i => (List.range' 1 r).filter
        (fun j => if s then decide (2*r+1-j ∈ signedColumn r b i) else decide (j ∉ signedColumn r b i))) =
      (List.finRange 3).map (fun i => cutRow s r b i r) := List.map_congr_left (fun i _ => selectedRow s r b i)
  simp only [Function.comp_def]
  rw [show List.map _ (List.finRange 3) = _ from hm]
  apply List.filter_eq_self.mpr
  intro row hh
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hh
  simp [row_nonempty s r b i hr]

private theorem cutRows_three (s : Bool) (r : Nat) (b : Nat → Bool) :
    cutRows s r b = [cutRow s r b 0 r,cutRow s r b 1 r,cutRow s r b 2 r] := rfl

private theorem actual_onLetter (s : Bool) (r : Nat) (b : Nat → Bool) (h u : Nat) (hu : u<r) :
    onLetter (cutRows s r b) h u = rowCount (fun i => boxAt s r b i u) h := by
  have he (i : Fin 3) : decide (u+1 ∈ cutRow s r b i r) = boxAt s r b i u := by
    simp [mem_cutRow,hu]
  have ff : List.finRange 3 = [0,1,2] := rfl
  simp only [onLetter,cutRows_three,rowCount,ff]
  cases h with
  | zero => rfl
  | succ h =>
    cases h with
    | zero => simp [List.filter_cons,he] <;> cases boxAt s r b 0 u <;> cases boxAt s r b 1 u <;> cases boxAt s r b 2 u <;> simp
    | succ h =>
      cases h with
      | zero => simp [List.filter_cons,he] <;> cases boxAt s r b 0 u <;> cases boxAt s r b 1 u <;> cases boxAt s r b 2 u <;> simp
      | succ h =>
        simp [List.filter_cons,he] <;> cases boxAt s r b 0 u <;> cases boxAt s r b 1 u <;> cases boxAt s r b 2 u <;> simp

private theorem actual_previous (s : Bool) (r : Nat) (b : Nat → Bool) (u : Nat) (hu : u≤r) :
    previous (cutRows s r b) u = rankBefore (fun u i => boxAt s r b i u) u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [previous,rankBefore,ih (by omega),actual_onLetter s r b _ u (by omega)]
    rfl

private theorem rowRank (s : Bool) (r : Nat) (b : Nat → Bool) (i : Fin 3) :
    (cutRow s r b i r).map (fun j => previous (cutRows s r b) (j-1) +
        onLetter (cutRows s r b) (i.val+1) (j-1)) =
    (cutRow s r b i r).map (fun j => 3*((j-1)/2)+i.val+1) := by
  apply List.map_congr_left
  intro j hj
  obtain ⟨hj0,hbox⟩ := List.mem_filter.mp hj
  obtain ⟨u,hu,rfl⟩ := List.mem_range'.mp hj0
  simp only [Nat.one_mul,show ∀ u:Nat,1+u-1=u by omega] at *
  rw [actual_previous s r b u (by omega),actual_onLetter s r b _ u hu]
  exact standard_rank s r b i u hu hbox

def numberedRow (s : Bool) (r : Nat) (b : Nat → Bool) (i : Fin 3) (n : Nat) :=
  (cutRow s r b i n).map (fun j => 3*((j-1)/2)+i.val+1)

theorem actual_standardized (s : Bool) (r : Nat) (b : Nat → Bool) (hr : 2≤r) :
    standardized (rawRows s r (signedColumns r b)) =
      [numberedRow s r b 0 r,numberedRow s r b 1 r,numberedRow s r b 2 r] := by
  rw [actual_rawRows s r b hr]
  change [_,_,_] = _
  simp only [List.cons.injEq, and_true]
  exact ⟨rowRank s r b 0,rowRank s r b 1,rowRank s r b 2⟩

private theorem numbered_succ (s : Bool) (r : Nat) (b : Nat → Bool) (i : Fin 3) (n : Nat) :
    numberedRow s r b i (n+1) = numberedRow s r b i n ++
      (if boxAt s r b i n then [3*(n/2)+i.val+1] else []) := by
  unfold numberedRow cutRow
  rw [List.range'_1_concat,List.filter_append,List.map_append]
  have he : 1+n-1=n := by omega
  by_cases h : boxAt s r b i n=true <;> simp [he,h]

private theorem numbered_pairs (s : Bool) (r : Nat) (b : Nat → Bool) (i : Fin 3)
    (k : Nat) (h : 2*k ≤ r) :
    numberedRow s r b i (2*k) = tableRow (i.val+1) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,numbered_succ,numbered_succ,ih (by omega),tableRow_succ,
      box_even s r b i k (by omega),box_odd s r b i k (by omega)]
    have h0 : (2*k)/2=k := by omega
    have h1 : (2*k+1)/2=k := by omega
    by_cases w : i.val < blockWidth s r b k
    · simp [w,show ¬blockWidth s r b k ≤ i.val by omega,h0,Nat.add_assoc]
    · simp [w,show blockWidth s r b k ≤ i.val by omega,h1,Nat.add_assoc]

def remainderHeight (r : Nat) (b : Nat → Bool) : Nat :=
  if r%2=0 then 0 else width (b (r/2))

def cutDimension (r : Nat) (b : Nat → Bool) := 3*(r/2)+remainderHeight r b

private theorem remainder_lt (r : Nat) (b : Nat → Bool) : remainderHeight r b < 3 := by
  unfold remainderHeight width
  by_cases h : r%2=0 <;> cases b (r/2) <;> simp [h]

private theorem numbered_final (s : Bool) (r : Nat) (b : Nat → Bool) (i : Fin 3) :
    numberedRow s r b i r =
      tableRow (i.val+1) (r/2) ++
      (if i.val < remainderHeight r b then [3*(r/2)+i.val+1] else []) := by
  let k := r/2
  by_cases parity : r%2=0
  · have hr : r=2*k := by dsimp [k]; omega
    rw [show numberedRow s r b i r=tableRow (i.val+1) k from hr ▸ numbered_pairs s r b i k (by omega)]
    simp [remainderHeight,parity,k]
  · have hr : r=2*k+1 := by dsimp [k]; omega
    have hw : blockWidth s r b k=width (b (r/2)) := by
      have h : r-1-k=r/2 := by dsimp [k] at *; omega
      cases s <;> simp [blockWidth,h,k]
    have H := numbered_succ s r b i (2*k)
    rw [←hr,numbered_pairs s r b i k (by omega),box_even s r b i k (by omega),hw] at H
    simpa [k,remainderHeight,parity] using H

/-- The actual two arrays of Lemma 4B.1 on a signed matching at an aligned
cut agree with the insertion and recording tableaux of the displayed lower
permutation. No rank, row or coordinate identification is assumed here. -/
theorem aligned_arrays (s : Bool) (r : Nat) (b : Nat → Bool) (hr : 2≤r) :
    standardized (rawRows s r (signedColumns r b)) =
      columnTable (cutDimension r b / 3) (cutDimension r b % 3) := by
  rw [actual_standardized s r b hr,numbered_final,numbered_final,numbered_final]
  have he := remainder_lt r b
  have h0 : cutDimension r b / 3=r/2 := by unfold cutDimension; omega
  have h1 : cutDimension r b % 3=remainderHeight r b := by unfold cutDimension; omega
  have hk : r/2≠0 := by omega
  rw [h0,h1]
  rcases show remainderHeight r b=0 ∨ remainderHeight r b=1 ∨ remainderHeight r b=2 by omega with h|h|h <;>
    simp [h,columnTable,table,hk]

theorem aligned_lower_RSK (r : Nat) (b : Nat → Bool) (hr : 2≤r) :
    WebMu.Revised.RSKBumping.computation (reversedTriples (cutDimension r b)) =
      ⟨standardized (rawRows false r (signedColumns r b)),
       standardized (rawRows true r (signedColumns r b))⟩ := by
  rw [lower_label_RSK,aligned_arrays false r b hr,aligned_arrays true r b hr]

/-- Pair orientations indexed in the same order as the physical boundary
weights. The value at an unused index has no effect. -/
def signAt (bs : List Bool) (j : Nat) : Bool := (bs.drop j).head?.getD false

theorem cutDimension_eq_dimension (bs : List Bool) :
    cutDimension bs.length (signAt bs) = dimension bs := by
  let r := bs.length
  let k := r/2
  by_cases e : r%2=0
  · have hr : r=2*k := by dsimp [k]; omega
    have h := even_prefix bs k (by dsimp [r,k] at *; omega)
    rw [←hr] at h
    change 3*k + remainderHeight r _ = 3*r - ((weights bs).take r).sum
    rw [h]; simp [remainderHeight,e]; omega
  · have hr : r=2*k+1 := by dsimp [k]; omega
    have h := odd_prefix bs k (by dsimp [r,k] at *; omega)
    rw [←hr] at h
    change 3*k + remainderHeight r _ = 3*r - ((weights bs).take r).sum
    rw [h]
    have w : width (signAt bs k) + nextWeight (bs.drop k) = 3 := by
      unfold width signAt nextWeight
      cases he : (bs.drop k).head? with
      | none => rfl
      | some b => cases b <;> rfl
    simp only [remainderHeight,if_neg e]
    change 3*k + width (signAt bs k) = _
    omega

theorem aligned_normalized_lower (bs : List Bool) (hr : 2≤bs.length) :
    let B := normalize bs
    WebMu.Revised.RSKBumping.computation (reversedTriples (3*bs.length/2)) =
      ⟨standardized (rawRows false B.length (signedColumns B.length (signAt B))),
       standardized (rawRows true B.length (signedColumns B.length (signAt B)))⟩ := by
  dsimp only
  have H := aligned_lower_RSK (normalize bs).length (signAt (normalize bs))
    (by simpa [normalize_length] using hr)
  rwa [cutDimension_eq_dimension,normalized_dimension] at H

/-- Collect the paired-leg stars of the binary construction. Each marked star
inserts two legs as a single adjacent pair. The first-leg sign can be taken
from any bipartite orientation. Size and lower-label calculations work for
each such assignment of signs and any cyclic reordering of the pairs. -/
def cornerSigns (stars : List BinaryGeometry.Star) (orientation : BinaryGeometry.Star → Bool) :=
  (stars.filter (fun s => s.2.length=s.1+1)).map orientation

theorem cornerSigns_legs (stars : List BinaryGeometry.Star) (o : BinaryGeometry.Star → Bool) :
    2*(cornerSigns stars o).length = BinaryGeometry.numLegs stars := by
  induction stars with
  | nil => rfl
  | cons s xs ih =>
    by_cases marked : s.2.length=s.1+1
    · simp [cornerSigns,BinaryGeometry.numLegs,BinaryGeometry.endsAt,marked,List.filter_cons] at ih ⊢
      omega
    · simpa [cornerSigns,BinaryGeometry.numLegs,BinaryGeometry.endsAt,marked,List.filter_cons] using ih

theorem binary_corner_dimension (n : Nat) (hn : 4≤n)
    (a : BinaryGeometry.Assignment (BinaryRail.wordFor n)) (o : BinaryGeometry.Star → Bool) :
    dimension (normalize (cornerSigns a.stars o)) ≤ 12*((n-2).log2+1)-2 := by
  apply binary_dimension_bound n hn a
  rw [(total_weights _).1,cornerSigns_legs]

theorem binary_corner_lower (a : BinaryGeometry.Assignment word) (o : BinaryGeometry.Star → Bool) :
    let bs := cornerSigns a.stars o
    let B := normalize bs
    WebMu.Revised.RSKBumping.computation (reversedTriples (3*bs.length/2)) =
      ⟨standardized (rawRows false B.length (signedColumns B.length (signAt B))),
       standardized (rawRows true B.length (signedColumns B.length (signAt B)))⟩ := by
  apply aligned_normalized_lower
  have h := cornerSigns_legs a.stars o
  rw [BinaryGeometry.leg_count] at h
  omega

end MuThree.FlagLabels
