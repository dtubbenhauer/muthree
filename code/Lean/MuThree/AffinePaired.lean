import MuThree.AffineScan

namespace MuThree.Affine

/-- A freely rounded middle pair takes its negative choice in this row. -/
def hasDown (choice : Nat → Nat → Bool) (i : Nat) : Prop :=
  ∃ r, 1<r ∧ r+1<i ∧ r%2=1 ∧ choice i r=false

private theorem paired_bound (choice : Nat → Nat → Bool) (i r : Nat) :
    -1 ≤ (paired choice).height i r ∧ (paired choice).height i r ≤ 1 := by
  simp only [paired,pairedHeight]
  repeat' split <;> omega

private theorem height_nonneg_of_no_down (choice : Nat → Nat → Bool) {i r : Nat} (hr : r≤i)
    (noDown : ¬hasDown choice i) : 0 ≤ (paired choice).height i r := by
  simp only [paired,pairedHeight]
  split
  · rename_i h
    split
    · omega
    · rename_i hneg
      have he : r≠i := by omega
      have hf : choice i r = false := by cases hc : choice i r <;> simp_all
      have hp : hasDown choice i := ⟨r,by omega,by omega,h.2,hf⟩
      exact False.elim (noDown hp)
  · omega

private theorem down_witness (m : Nat) (choice : Nat → Nat → Bool) {i : Nat} (even : i%2=0)
    (down : hasDown choice i) : ∃ r, deficit m (paired choice) i r = 1 := by
  obtain ⟨r,hm,hn,ho,hc⟩ := down
  cases i with
  | zero => omega
  | succ j =>
    cases r with
    | zero => omega
    | succ r =>
      have d := deficit_formula m (paired choice) (i:=j) (r:=r) (by omega)
      have odd₁ : j%2=1 := by omega
      have odd₂ : (j+2)%2=1 := by omega
      have f := (paired choice).flat j odd₁ r
      have g := (paired choice).flat (j+2) odd₂ (r+1)
      have a : (paired choice).height (j+1) r = 0 := by
        simp [paired,pairedHeight,show r%2≠1 by omega]
      have b : (paired choice).height (j+1) (r+1) = -1 := by
        simp [paired,pairedHeight,even,ho,hc]; omega
      rw [f,g,a,b] at d
      simp only [corner] at d
      refine ⟨r+1,?_⟩
      repeat' split at d <;> omega

private theorem odd_witness (m : Nat) (choice : Nat → Nat → Bool) {i : Nat} (odd : i%2=1)
    (large : 3≤i) : deficit m (paired choice) i 1 = 1 := by
  cases i with
  | zero => omega
  | succ j =>
    have d := deficit_formula m (paired choice) (i:=j) (r:=0) (by omega)
    have a := (paired choice).first (j+2) (by omega) (by omega)
    have b := (paired choice).flat (j+1) odd 1
    simp only [Nat.zero_add,corner,(paired choice).start,a,b] at d
    repeat' split at d <;> omega

private theorem no_down_deficit (m : Nat) (choice : Nat → Nat → Bool) {i : Nat} (even : i%2=0)
    (positive : 0<i) (noDown : ¬ hasDown choice i) (r : Nat) : deficit m (paired choice) i r ≤ 0 := by
  by_cases out : i<r
  · rw [deficit_outside m _ positive out]; omega
  cases r with
  | zero => simp [deficit,letterCount,prefixBoxes,rowSum]
  | succ r =>
    cases i with
    | zero => omega
    | succ j =>
      have d := deficit_formula m (paired choice) (i:=j) (r:=r) (by omega)
      have a := (paired choice).flat (j+2) (by omega) (r+1)
      have b := (paired choice).flat j (by omega) r
      have c := height_nonneg_of_no_down choice (i:=j+1) (r:=r+1) (by omega) noDown
      have e := height_nonneg_of_no_down choice (i:=j+1) (r:=r) (by omega) noDown
      have cornerBound : corner (j+2) (r+1) - corner (j+1) (r+1) - corner (j+1) r + corner j r ≤ 0 := by
        simp only [corner]
        repeat' split <;> omega
      omega

private theorem first_deficit (m : Nat) (choice : Nat → Nat → Bool) (r : Nat) :
    deficit m (paired choice) 1 r ≤ 0 := by
  cases r with
  | zero => simp [deficit,letterCount,prefixBoxes,rowSum]
  | succ r =>
    cases r with
    | zero =>
      have d := deficit_formula m (paired choice) (i:=0) (r:=0) (by omega)
      change deficit m (paired choice) 1 1 ≤ 0
      change 2 * deficit m (paired choice) 1 1 = _ at d
      have he : 2 * deficit m (paired choice) 1 1 = 0 := d
      omega
    | succ r => rw [deficit_outside m _ (by omega) (by omega)]; omega

/-- The exact wrap classification for (7C.1), including i=1,2. -/
theorem paired_wrap_iff (m : Nat) (hm : 2≤m) (choice : Nat → Nat → Bool) {i : Nat}
    (hi : 0<i) (ht : i<2*m+1) (scan : ChargeStep m (paired choice) i) :
    (wraps scan.pairs = 1 ↔ (i%2=1 ∧ 3≤i) ∨ (i%2=0 ∧ hasDown choice i)) ∧ wraps scan.pairs ≤ 1 := by
  have maxWrap := step_wrap_bound m 1 hm (by omega) (paired choice)
    (by intro j _ r _; exact paired_bound choice j r) hi ht scan
  refine ⟨⟨?_,?_⟩,maxWrap⟩
  · intro w
    obtain ⟨r,hr⟩ := greedy_wraps_attained _ scan.scan
    rw [scan_deficit m hm _ hi ht scan r,w] at hr
    by_cases p : i%2=0
    · by_cases hd : hasDown choice i
      · exact Or.inr ⟨p,hd⟩
      · have z := no_down_deficit m choice p hi hd r
        omega
    · by_cases h : i=1
      · subst i
        have := first_deficit m choice r
        omega
      · exact Or.inl ⟨by omega,by omega⟩
  · intro which
    have pick : ∃ r, deficit m (paired choice) i r = 1 := by
      rcases which with ⟨p,h⟩ | ⟨p,h⟩
      · exact ⟨1,odd_witness m choice p h⟩
      · exact down_witness m choice p h
    obtain ⟨r,hr⟩ := pick
    have h := matchDeficit_le_wraps scan.pairs r
    rw [scan_deficit m hm _ hi ht scan r,hr] at h
    omega

/-- A subfamily of the top charge: the first free pair in every eligible row
is down. All remaining free pairs can still be selected independently. -/
def forceFirstDown (bits : Nat → Nat → Bool) (i r : Nat) : Bool := if r=3 then false else bits i r

private theorem forced_wrap (m : Nat) (hm : 2≤m) (bits : Nat → Nat → Bool) {i : Nat}
    (hi : 0<i) (ht : i<2*m+1) (s : ChargeStep m (paired (forceFirstDown bits)) i) :
    wraps s.pairs = (if i=3 ∨ 5≤i then 1 else 0) := by
  have ⟨criterion,cap⟩ := paired_wrap_iff m hm (forceFirstDown bits) hi ht s
  split
  · rename_i large
    apply criterion.mpr
    by_cases odd : i%2=1
    · exact Or.inl ⟨odd,by omega⟩
    · exact Or.inr ⟨by omega,3,by omega,by omega,by decide,by simp [forceFirstDown]⟩
  · rename_i small
    by_cases one : wraps s.pairs=1
    · rcases criterion.mp one with ⟨p,h⟩ | ⟨p,r,h₁,h₂,h₃,_⟩ <;> omega
    · omega

private theorem late_full_cost (m : Nat) (hm : 2≤m) (bits : Nat → Nat → Bool)
    {i n cost : Nat} {rows : List Nat} (scan : ChargeScan m (paired (forceFirstDown bits)) i rows n cost)
    (late : 5≤i) (finish : i+n=2*m+1) : cost = triangular n := by
  induction scan with
  | stop => rfl
  | @next i n rest s tail ih =>
    have w := forced_wrap m hm bits (i:=i) (by omega) (by omega) s
    simp [late] at w
    have h := ih (by omega) (by omega)
    simp [w,h,triangular,show 2*m+1-i=n+1 by omega]

private theorem first_step_cost (m : Nat) (hm : 2≤m) (bits : Nat → Nat → Bool)
    {i n cost : Nat} {rows : List Nat}
    (scan : ChargeScan m (paired (forceFirstDown bits)) i rows (n+1) cost)
    (positive : 0<i) (finish : i+(n+1)=2*m+1) :
    ∃ tailCost tailRows,
      ChargeScan m (paired (forceFirstDown bits)) (i+1) tailRows n tailCost ∧
      cost = (2*m+1-i)*(if i=3 ∨ 5≤i then 1 else 0)+tailCost := by
  cases scan with
  | next s tail =>
    exact ⟨_,_,tail,by rw [forced_wrap m hm bits positive (by omega) s]⟩

/-- A uniform, freely variable subfamily at exactly the degree d_* in
Theorem 1E.3. This equality concerns the cyclic charge scan itself. -/
theorem forced_top_charge (m : Nat) (hm : 2≤m) (bits : Nat → Nat → Bool)
    {rows : List Nat} {cost : Nat}
    (scan : ChargeScan m (paired (forceFirstDown bits)) 1 rows (2*m) cost) :
    cost = m*(m-1)+(m-2)^2 := by
  let k := 2*m-4
  have len : 2*m=k+1+1+1+1 := by dsimp [k]; omega
  rw [len] at scan
  obtain ⟨c₂,r₂,s₂,h₁⟩ := first_step_cost m hm bits scan (by omega) (by omega)
  obtain ⟨c₃,r₃,s₃,h₂⟩ := first_step_cost m hm bits s₂ (by omega) (by omega)
  obtain ⟨c₄,r₄,s₄,h₃⟩ := first_step_cost m hm bits s₃ (by omega) (by omega)
  obtain ⟨c₅,r₅,s₅,h₄⟩ := first_step_cost m hm bits s₄ (by omega) (by omega)
  have h₅ := late_full_cost m hm bits s₅ (by omega) (by omega)
  have sum : 2*triangular k=k*(k+1) := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [triangular]; grind
  simp at h₁ h₂ h₃ h₄
  let x := m-2
  have ms : m = x+2 := by dsimp [x]; omega
  have ks : k = 2*x := by omega
  have hs : triangular k = x*(2*x+1) := by
    rw [ks] at sum
    rw [ks]
    have n : 2*x*(2*x+1) = 2*(x*(2*x+1)) := by grind
    omega
  simp only [h₁,h₂,h₃,h₄,h₅,hs]
  rw [ms]
  simp
  grind

end MuThree.Affine
