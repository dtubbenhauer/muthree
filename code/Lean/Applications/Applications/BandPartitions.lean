import MuThree.AffineFirstCharges
import Applications.BandSubsets
import Mathlib.Order.WellFounded
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Card

namespace MuThree.Application.BandPartitions

open Affine.Band Finset Filter Topology

/-- A row at index r forces a rectangle of height r+1 inside the diagram. -/
private theorem rectangle_le (p : Shape) (hp : partition p) (hs : sizeIs p i) (r : ℕ) :
    (r+1)*p r ≤ i := by
  have anti : Antitone p := antitone_nat_of_succ_le hp.1
  have rectangle (t : ℕ) (ht : t ≤ r+1) : t*p r ≤ area p t := by
    induction t with
    | zero => simp [area]
    | succ t ih =>
      rw [Nat.succ_mul, area]
      exact Nat.add_le_add (ih (by omega)) (anti (by omega))
  exact (rectangle _ le_rfl).trans (prefix_le_size p hs (r+1))

private def column (p : Shape) (hp : partition p) (c : ℕ) : ℕ :=
  Nat.find (show ∃ r, p r ≤ c by
    obtain ⟨r,hr⟩ := hp.2
    exact ⟨r, by simp [hr r le_rfl]⟩)

private theorem column_le_iff (p : Shape) (hp : partition p) (c r : ℕ) :
    column p hp c ≤ r ↔ p r ≤ c := by
  unfold column
  constructor
  · intro h
    exact (antitone_nat_of_succ_le hp.1 h).trans (Nat.find_spec (p:=fun r => p r ≤ c) _)
  · exact Nat.find_min' (p:=fun r => p r ≤ c) _

private theorem area_sum (p : Shape) (n : ℕ) :
    ∑ j ∈ range n, p j = area p n := by
  induction n with
  | zero => simp [area]
  | succ n ih => rw [sum_range_succ, ih, area]

private theorem initial_count (n k : ℕ) :
    (∑ j ∈ range n, if j < k then 1 else 0) = min n k := by
  have eq : (range n).filter (· < k) = range (min n k) := by ext; simp
  simp [Finset.sum_boole, eq]

private theorem column_sum (p : Shape) (hp : partition p) (hs : sizeIs p i) (m : ℕ) :
    ∑ c ∈ range m, column p hp c ≤ i := by
  have zero : p i = 0 := by
    by_contra! pos
    have h := Nat.mul_le_mul_left (i+1) (show 1 ≤ p i by omega)
    have bound := rectangle_le p hp hs i
    simp only [Nat.mul_one] at h
    omega
  have cols (c : ℕ) : column p hp c ≤ i := (column_le_iff _ _ _ _).mpr (by rw [zero]; omega)
  have box (r c : ℕ) : r < column p hp c ↔ c < p r := by
    simp only [← not_le, column_le_iff]
  calc
    _ = ∑ c ∈ range m, ∑ r ∈ range i, if r < column p hp c then 1 else 0 := by
      apply sum_congr rfl
      intro c _
      rw [initial_count, min_eq_right (cols c)]
    _ = ∑ r ∈ range i, ∑ c ∈ range m, if c < p r then 1 else 0 := by
      rw [sum_comm]
      simp_rw [box]
    _ ≤ ∑ r ∈ range i, p r := sum_le_sum (by intro r _; rw [initial_count]; exact min_le_right _ _)
    _ ≤ i := (area_sum p i) ▸ (prefix_le_size p hs i)

private def shifted {m : ℕ} (f : ℕ → ℕ) (j : Fin m) := f j + (m - j.val)
private def shiftedSet (m : ℕ) (f : ℕ → ℕ) := univ.image (shifted (m:=m) f)
private def roster (m : ℕ) := (range (3*m^2+1)).powerset.filter (fun s => (∑ j ∈ s, j) ≤ 3*m^2)

private theorem shifted_strict (hf : Antitone f) (m : ℕ) : StrictAnti (shifted (m:=m) f) := by
  intro j k hj
  have h : j.val < k.val := hj
  have h' := hf h.le
  unfold shifted
  omega

private theorem shifted_mem (hf : Antitone f) (hs : ∑ j ∈ range m, f j ≤ m^2) :
    shiftedSet m f ∈ roster m := by
  have shiftSum : ∑ j ∈ shiftedSet m f, j ≤ 3*m^2 := by
    unfold shiftedSet
    rw [sum_image (fun _ _ _ _ h => (shifted_strict hf m).injective h)]
    simp only [shifted, sum_add_distrib]
    have rows : ∑ j : Fin m, f j ≤ m^2 := by simpa [Fin.sum_univ_eq_sum_range] using hs
    have rest : ∑ j : Fin m, (m-j.val) ≤ m^2 := by
      calc
        _ ≤ ∑ _j : Fin m, m := sum_le_sum (fun _ _ => Nat.sub_le _ _)
        _ = _ := by simp [sq]
    omega
  apply mem_filter.mpr
  refine ⟨mem_powerset.mpr ?_,shiftSum⟩
  intro a ha
  have hl : a ≤ ∑ j ∈ shiftedSet m f, j := single_le_sum (f:=fun j : ℕ => j) (fun _ _ => Nat.zero_le _) ha
  exact mem_range.mpr (by omega)

private theorem shifted_injective {m : ℕ} (hf : Antitone f) (hg : Antitone g)
    (h : shiftedSet m f = shiftedSet m g) (j : Fin m) : f j = g j := by
  have rangeEq : Set.range (shifted (m:=m) f) = Set.range (shifted (m:=m) g) := by
    simpa [shiftedSet] using congrArg (fun s : Finset ℕ => (s : Set ℕ)) h
  have eq := congrFun (((shifted_strict hf m).range_inj (shifted_strict hg m)).mp rangeEq) j
  exact Nat.add_right_cancel eq

/-- The first m rows and columns determine a diagram of at most m² boxes.
Each decreasing row or column sequence becomes a small subset after adding
(m,m−1,…,1), so the weighted-subset bound can count the possible diagrams. -/
private theorem per_size (R : SchurData r K) {m i : ℕ} (hi : i ≤ m^2) :
    (R.parts i).length ≤ (roster m).card^2 := by
  classical
  let S := (R.parts i).toFinset
  have props (p : S) : partition p.val ∧ sizeIs p.val i :=
    (R.enumerates i _).mp (List.mem_toFinset.mp p.property)
  have anti (p : S) : Antitone p.val := antitone_nat_of_succ_le (props p).1.1
  let col (p : S) := column p.val (props p).1
  have ca (p : S) : Antitone (col p) := by
    intro c d cd
    have h := (column_le_iff p.val (props p).1 c (col p c)).mp le_rfl
    exact (column_le_iff p.val (props p).1 d (col p c)).mpr (h.trans cd)
  let encode (p : S) : (roster m) × (roster m) :=
    (⟨shiftedSet m p.val, shifted_mem (anti p) <| by rw [area_sum]; exact (prefix_le_size _ (props p).2 m).trans hi⟩,
     ⟨shiftedSet m (col p), shifted_mem (ca p) ((column_sum p.val (props p).1 (props p).2 m).trans hi)⟩)
  have narrow (p : S) {j : ℕ} (hj : m ≤ j) : p.val j ≤ m := by
    by_contra! large
    have too := (Nat.mul_le_mul (show m+1 ≤ j+1 by omega) large).trans
      (rectangle_le _ (props p).1 (props p).2 j)
    nlinarith
  have inj : Function.Injective encode := by
    intro p q h
    apply Subtype.ext
    funext j
    by_cases small : j < m
    · exact shifted_injective (anti p) (anti q)
        (congrArg (fun t : (roster m) × (roster m) => t.1.val) h) ⟨j,small⟩
    · have cols := shifted_injective (ca p) (ca q)
          (congrArg (fun t : (roster m) × (roster m) => t.2.val) h)
      have eqAt (c : ℕ) (hc : c<m) : p.val j ≤ c ↔ q.val j ≤ c := by
        rw [← column_le_iff _ (props p).1, ← column_le_iff _ (props q).1]
        exact Iff.of_eq (congrArg (· ≤ j) (cols ⟨c,hc⟩))
      have up := narrow p (j:=j) (by omega)
      have uq := narrow q (j:=j) (by omega)
      by_contra! diff
      rcases lt_or_gt_of_ne diff with hl|hl
      · exact (Nat.not_le_of_gt hl) ((eqAt _ (by omega)).mp le_rfl)
      · exact (Nat.not_le_of_gt hl) ((eqAt _ (by omega)).mpr le_rfl)
  have count := Fintype.card_le_of_injective encode inj
  have card : Fintype.card S = (R.parts i).length :=
    (Fintype.card_coe _).trans (List.toFinset_card_of_nodup (R.parts_nodup i))
  rw [card] at count
  simpa [sq] using count

private theorem cumulative_roster (R : SchurData r K) {m n : ℕ} (hn : n ≤ m^2) :
    symSum (List.range (n+1)) (fun i => (R.parts i).length) ≤ (n+1)*(roster m).card^2 := by
  have constant (xs : List ℕ) (b : ℕ) : symSum xs (fun _ => b) = xs.length*b := by
    induction xs with
    | nil => simp [symSum, Affine.Parabolic.sumBy]
    | cons x xs ih =>
      change b + symSum xs (fun _ => b) = (xs.length+1)*b
      rw [ih, Nat.add_mul]; omega
  calc
    _ ≤ symSum (List.range (n+1)) (fun _ => (roster m).card^2) := sym_mono _ (by
      intro i hi
      exact per_size R (by have := List.mem_range.mp hi; omega))
    _ = _ := by rw [constant, List.length_range]
/-- The empty partition occurs at degree zero in the Schur enumeration. -/
theorem cumulative_pos (R : SchurData r K) (n : ℕ) :
    0 < symSum (List.range (n+1)) (fun i => (R.parts i).length) := by
  let zeroShape : Shape := fun _ => 0
  have member : zeroShape ∈ R.parts 0 := (R.enumerates 0 _).mpr
    ⟨⟨fun _ => le_rfl,0,fun _ _ => rfl⟩,0,fun _ _ => rfl,rfl⟩
  have pos : 0 < (R.parts 0).length := List.length_pos_iff.mpr (List.ne_nil_of_mem member)
  exact pos.trans_le (sum_has _ (fun i => (R.parts i).length) 0 (List.mem_range.mpr (by omega)))

/-- For n ≤ m² an elementary bound for the logarithm of the entire population
of Young diagrams of size at most n. The constant is independent of the rank. -/
theorem log_cumulative_le (R : SchurData r K) {m n : ℕ} (hm : 1 ≤ m) (hn : n ≤ m^2) :
    Real.log ((symSum (List.range (n+1)) (fun i => (R.parts i).length) : ℕ) : ℝ) ≤
      Real.log ((n:ℝ)+1) + 10*(m:ℝ) := by
  have count : ((symSum (List.range (n+1)) (fun i => (R.parts i).length):ℕ):ℝ) ≤
      ((n:ℝ)+1)*((roster m).card:ℝ)^2 := by exact_mod_cast cumulative_roster R hn
  have small : ((roster m).card:ℝ) ≤ Real.exp (5*(m:ℝ)) := small_subsets (3*m^2+1) m hm
  have sharp : ((roster m).card:ℝ)^2 ≤ Real.exp (10*(m:ℝ)) := by
    calc
      _ ≤ (Real.exp (5*(m:ℝ)))^2 := pow_le_pow_left₀ (by positivity) small 2
      _ = _ := by rw [sq,← Real.exp_add]; ring_nf
  have final := count.trans (mul_le_mul_of_nonneg_left sharp (by positivity))
  have pos : (0:ℝ) < (symSum (List.range (n+1)) (fun i => (R.parts i).length):ℕ) :=
    by exact_mod_cast cumulative_pos R n
  calc
    _ ≤ Real.log (((n:ℝ)+1)*Real.exp (10*m)) := Real.log_le_log pos final
    _ = _ := by rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp]

/-- The square-root estimate for the cumulative partition count cited in §7D. -/
theorem log_cumulative_sqrt (R : SchurData r K) (n : ℕ) :
    Real.log ((symSum (List.range (n+1)) (fun i => (R.parts i).length) : ℕ) : ℝ) ≤
      Real.log ((n:ℝ)+1) + 10*((Nat.sqrt n:ℝ)+1) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (log_cumulative_le R (m:=Nat.sqrt n+1) (n:=n) (by omega) (Nat.lt_succ_sqrt' n).le)

/-- The estimate on the cumulative partition count in the proof following
Lemma 7D.1, with the functions and natural-number index in that statement. -/
theorem log_cumulative_isBigO (R : SchurData r K) :
    (fun n : ℕ => Real.log ((symSum (List.range (n+1)) (fun i => (R.parts i).length) : ℕ) : ℝ))
        =O[atTop] (fun n : ℕ => Real.sqrt (n:ℝ) + Real.log ((n:ℝ)+1)) := by
  apply Asymptotics.IsBigO.of_bound 20
  filter_upwards [eventually_ge_atTop 1] with n hn
  have low : (1:ℝ) ≤ (symSum (List.range (n+1)) (fun i => (R.parts i).length) : ℕ) := by
    exact_mod_cast cumulative_pos R n
  have root_le : (Nat.sqrt n:ℝ) ≤ Real.sqrt (n:ℝ) := Real.le_sqrt_of_sq_le
    (by exact_mod_cast (Nat.sqrt_le' n))
  have one_le : 1 ≤ Real.sqrt (n:ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast (show 1^2 ≤ n by omega))
  have log_ge : 0 ≤ Real.log ((n:ℝ)+1) := Real.log_nonneg (by have hz : (0:ℝ) ≤ n := Nat.cast_nonneg _; linarith)
  change ‖Real.log _‖ ≤ _ * ‖Real.sqrt (n:ℝ) + Real.log ((n:ℝ)+1)‖
  rw [Real.norm_of_nonneg (Real.log_nonneg low),Real.norm_of_nonneg (add_nonneg (Real.sqrt_nonneg _) log_ge)]
  linarith [log_cumulative_sqrt R n]
end MuThree.Application.BandPartitions
