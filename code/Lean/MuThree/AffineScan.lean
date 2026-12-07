import MuThree.AffineTableau

namespace MuThree.Affine

/-- Consecutive transitions in a cyclic charge scan. The targets, in encounter
order, become the sources for the next letter. A wrap at i carries N-i. -/
inductive ChargeScan (m : Nat) (w : RoundingWalks) : Nat → List Nat → Nat → Nat → Prop where
  | stop (i : Nat) (rows : List Nat) : ChargeScan m w i rows 0 0
  | next {i n rest : Nat} (s : ChargeStep m w i)
      (tail : ChargeScan m w (i+1) (s.pairs.map Prod.snd) n rest) :
      ChargeScan m w i (s.pairs.map Prod.fst) (n+1) ((2*m+1-i)*wraps s.pairs+rest)

/-- Starting with any order of current-letter occurrences yields a full scan. -/
theorem scan_exists (m : Nat) (hm : 2≤m) (w : RoundingWalks) {i n : Nat} (hi : 0<i)
    (endAt : i+n = 2*m+1) (rows : List Nat)
    (order : rows.Perm (occurrences m w i (2*m+1))) :
    ∃ c, ChargeScan m w i rows n c := by
  induction n generalizing i rows with
  | zero => exact ⟨0,.stop _ _⟩
  | succ n ih =>
    obtain ⟨s,hs⟩ := chargeStep_exists m hm w hi (by omega) rows order
    obtain ⟨c,hc⟩ := ih (i:=i+1) (by omega) (by omega) _ s.targets
    exact ⟨_,hs ▸ ChargeScan.next s hc⟩

def triangular : Nat → Nat
  | 0 => 0
  | n+1 => n+1+triangular n

private theorem triangular_double (n : Nat) : 2*triangular n = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [triangular]; grind

theorem scan_bound (m h : Nat) (hm : 2≤m) (hh : 1≤h) (w : RoundingWalks)
    (bound : ∀ i ≤ 2*m+1, ∀ r ≤ i, -(h : Int) ≤ w.height i r ∧ w.height i r ≤ h)
    {i n cost : Nat} {rows : List Nat} (scan : ChargeScan m w i rows n cost) (hi : 0<i)
    (endAt : i+n=2*m+1) : cost ≤ h*triangular n := by
  induction scan with
  | stop => simp [triangular]
  | @next i n rest s tail ih =>
    have hw := step_wrap_bound m h hm hh w bound (i:=i) hi (by omega) s
    have ht := ih (by omega) (by omega)
    rw [show 2*m+1-i=n+1 by omega]
    calc
      (n+1)*wraps s.pairs+rest ≤ (n+1)*h+h*triangular n :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hw) ht
      _ = h*triangular (n+1) := by simp only [triangular]; grind

/-- The charge bound ha of Lemma 7C.2 for every complete right-to-left scan.
Here N=2m+1 and a = N(N-1)/2 = m(2m+1). -/
theorem full_charge_bound (m h : Nat) (hm : 2≤m) (hh : 1≤h) (w : RoundingWalks)
    (bound : ∀ i ≤ 2*m+1, ∀ r ≤ i, -(h : Int) ≤ w.height i r ∧ w.height i r ≤ h)
    {rows : List Nat} {cost : Nat} (scan : ChargeScan m w 1 rows (2*m) cost) :
    cost ≤ h*(m*(2*m+1)) := by
  have hsum : triangular (2*m) = m*(2*m+1) := by
    have eqn := triangular_double (2*m)
    have norm : (2*m)*(2*m+1) = 2*(m*(2*m+1)) := by grind
    omega
  simpa [hsum] using scan_bound m h hm hh w bound scan (by omega) (by omega)

end MuThree.Affine
