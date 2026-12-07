import MuThree.AffineFilling

namespace MuThree.Affine

/-! The tableau side of the Nelsen--Ram charge formula. Membership in a
charge class is defined on fillings of the actual diagram, independently
of the walk or GT construction used to exhibit some of these fillings. -/

def rowSize (m r : Nat) := (shiftedShape m r).toNat

def countThrough (m : Nat) (T : Cell m → Nat) (i r : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => countThrough m T i r k +
    (if hc : r<2*m+1 ∧ (↑(k+1) : Int) ≤ shiftedShape m r then
      if T ⟨(r,k+1),hc.1,by omega,hc.2⟩ = i then 1 else 0
     else 0)

def positionsOf (m : Nat) (T : Cell m → Nat) (i : Nat) : Nat → List Nat
  | 0 => []
  | r+1 => positionsOf m T i r ++ List.replicate (countThrough m T i r (rowSize m r)) (r+1)

private theorem row_nonneg' (m : Nat) (hm : 2≤m) (w : RoundingWalks) {i r : Nat} (ht : i≤2*m+1) :
    0≤rowLength m w i r := by
  unfold rowLength
  split
  · exact nonnegative m hm w ‹_› ht
  · omega

private theorem row_lower (m : Nat) (hm : 2≤m) (w : RoundingWalks) {i j : Nat}
    (hi : i≤j) (hj : j≤2*m+1) (r : Nat) : rowLength m w i r ≤ rowLength m w j r := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  induction k with
  | zero => simp
  | succ k ih =>
    exact Int.le_trans (ih (by omega) (by omega)) (row_grows m hm w (i:=i+k) (j:=r) (by omega))

private theorem count_cells (m : Nat) (hm : 2≤m) (w : RoundingWalks) {i r : Nat} (h₀ : 0<i)
    (hi : i≤2*m+1) (hr : r<2*m+1) (k : Nat) (hk : k≤rowSize m r) :
    countThrough m (filling m w) i r k =
      min k (rowLength m w i r).toNat - min k (rowLength m w (i-1) r).toNat := by
  induction k with
  | zero => simp [countThrough]
  | succ k ih =>
    have ind := ih (by omega)
    have p := row_nonneg' m hm w (i:=i) (r:=r) hi
    have q := row_nonneg' m hm w (i:=i-1) (r:=r) (by omega)
    have g := row_lower m hm w (i:=i-1) (j:=i) (by omega) hi r
    have bound : (↑(k+1) : Int)≤ shiftedShape m r := by unfold rowSize at hk; omega
    let x : Cell m := ⟨(r,k+1),hr,by change 0<k+1; omega,bound⟩
    have hits := filling_letter m hm w x (i:=i) (by omega) hi
    change filling m w x = i ↔ rowLength m w (i-1) r < (↑(k+1):Int) ∧
      (↑(k+1):Int)≤rowLength m w i r at hits
    rw [countThrough,ind,dif_pos ⟨hr,bound⟩]
    change _ + (if filling m w x = i then 1 else 0) = _
    split <;> omega

/-- The operational scan reads exactly the boxes of the concrete filling. -/
theorem positions_eq (m : Nat) (hm : 2≤m) (w : RoundingWalks) {i : Nat} (hi : 0<i)
    (ht : i≤2*m+1) {k : Nat} (hk : k≤2*m+1) :
    positionsOf m (filling m w) i k = occurrences m w i k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [positionsOf,occurrences,ih (by omega)]
    have hr : k<2*m+1 := by omega
    have top : rowLength m w (2*m+1) k = shiftedShape m k := by
      simp [rowLength,hr,final_row m hm w (show k≤2*m by omega)]
    have a := row_lower m hm w (i:=i) ht (Nat.le_refl _) k
    have b := row_lower m hm w (i:=i-1) (j:=i) (by omega) ht k
    have c := row_nonneg' m hm w (i:=i-1) (r:=k) (by omega)
    rw [top] at a
    have e := count_cells m hm w hi ht hr (rowSize m k) (Nat.le_refl _)
    have eqn : countThrough m (filling m w) i k (rowSize m k) =
        (rowLength m w i k - rowLength m w (i-1) k).toNat := by
      unfold rowSize at e ⊢
      omega
    rw [eqn]

structure ReadingStep (m : Nat) (T : Cell m → Nat) (i : Nat) where
  pairs : Matches
  scan : greedy pairs
  sources : (pairs.map Prod.fst).Perm (positionsOf m T i (2*m+1))
  targets : (pairs.map Prod.snd).Perm (positionsOf m T (i+1) (2*m+1))

inductive ReadingScan (m : Nat) (T : Cell m → Nat) : Nat → List Nat → Nat → Nat → Prop where
  | stop (i : Nat) (rows : List Nat) : ReadingScan m T i rows 0 0
  | next {i n rest : Nat} (s : ReadingStep m T i)
      (tail : ReadingScan m T (i+1) (s.pairs.map Prod.snd) n rest) :
      ReadingScan m T i (s.pairs.map Prod.fst) (n+1) ((2*m+1-i)*wraps s.pairs+rest)

theorem scan_of_walk (m : Nat) (hm : 2≤m) (w : RoundingWalks) {i k cost : Nat}
    {rows : List Nat} (s : ChargeScan m w i rows k cost) (hi : 0<i) (ht : i+k≤2*m+1) :
    ReadingScan m (filling m w) i rows k cost := by
  induction s with
  | stop => exact .stop _ _
  | @next i n rest s _ ih =>
    let step : ReadingStep m (filling m w) i :=
      ⟨s.pairs,s.scan,
        (positions_eq m hm w hi (by omega) (Nat.le_refl _)) ▸ s.sources,
        (positions_eq m hm w (show 0<i+1 by omega) (by omega) (Nat.le_refl _)) ▸ s.targets⟩
    exact ReadingScan.next step (ih (by omega) (by omega))

/-- Definition of the right-hand tableau class in Nelsen--Ram Theorem 4.12
for the shifted near-Steinberg shape, common content c=m-1 and charge j. -/
structure InChargeClass (m : Nat) (T : Cell m → Nat) (j : Nat) : Prop where
  alphabet : ∀ x, 1≤T x ∧ T x≤2*m+1
  rows : ∀ x y, x.val.1=y.val.1 → x.val.2≤y.val.2 → T x≤T y
  columns : ∀ x y, y.val.1=x.val.1+1 → x.val.2=y.val.2 → T x<T y
  content : ∀ i, 0<i → i≤2*m+1 → (positionsOf m T i (2*m+1)).length=m-1
  charge : ReadingScan m T 1 (positionsOf m T 1 (2*m+1)) (2*m) j

theorem top_fillings_charge (m : Nat) (hm : 2≤m) {T : Cell m → Nat} (hT : T ∈ topFillings m) :
    InChargeClass m T (m*(m-1)+(m-2)^2) := by
  obtain ⟨bits,_,rfl⟩ := List.mem_map.mp hT
  let w := topWalk m bits
  obtain ⟨cost,scan⟩ := scan_exists m hm w (i:=1) (n:=2*m) (by omega) (by omega)
    (occurrences m w 1 (2*m+1)) (List.Perm.refl _)
  have score := forced_top_charge m hm (middleBits m bits) scan
  refine ⟨filling_range m hm w,filling_rows m hm w,filling_columns m hm w,?_,?_⟩
  · intro i hi ht
    rw [positions_eq m hm w hi ht (Nat.le_refl _),occurrence_length m hm w hi ht]
  · rw [positions_eq m hm w (show 0<1 by omega) (by omega) (Nat.le_refl _),←score]
    exact scan_of_walk m hm w scan (by omega) (by omega)

/-- Literature interface. For every degree the coefficient is the size of
the entire semistandard charge class with the prescribed content. It
quantifies over all fillings, independently of the particular subfamily. -/
def NR_charge_formula (m : Nat) (kostka : Nat → Nat) : Prop :=
  ∀ j, ∃ ts : List (Cell m → Nat), ts.Nodup ∧ (∀ T, T∈ts ↔ InChargeClass m T j) ∧
    ts.length = kostka j

theorem nodup_subset_length {xs ys : List α} (hx : xs.Nodup)
    (inc : ∀ v ∈ xs, v ∈ ys) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have h := List.nodup_cons.mp hx
    have present := inc x (by simp)
    have sub (v : α) (hv : v∈xs) : v∈ys.erase x :=
      (List.mem_erase_of_ne (show v≠x by intro he; subst v; exact h.1 hv)).mpr (inc v (List.mem_cons_of_mem _ hv))
    have bound := ih h.2 sub
    have le := (List.perm_cons_erase present).length_eq
    simp at le
    simp
    omega

/-- The manuscript's first exponential leading rate, already attained in
one explicit degree d_* of the actual Kostka--Foulkes polynomial under the
ordinary charge formula from the literature. -/
theorem spherical_top_lower (m : Nat) (hm : 2≤m) (kostka : Nat → Nat)
    (nr : NR_charge_formula m kostka) :
    2^triangular (m-3) ≤ kostka (m*(m-1)+(m-2)^2) := by
  obtain ⟨ts,_,complete,count⟩ := nr (m*(m-1)+(m-2)^2)
  obtain ⟨number,distinct⟩ := distinct_top_fillings m hm
  have bound := nodup_subset_length (ys:=ts) distinct (fun T h => (complete T).mpr (top_fillings_charge m hm h))
  simpa [number,count] using bound

end MuThree.Affine
