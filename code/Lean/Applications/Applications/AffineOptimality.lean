import Applications.Comparison
import MuThree.AffineKostantMoment
import Mathlib.Data.List.Count

namespace MuThree.Application.AffineOptimality
open Affine Affine.Windows Affine.Mean

/-- In the near-Steinberg Weyl product the numerator of each positive
root is at most twice the denominator. -/
theorem dimension_upper (hm : 2 ≤ m) (W : CharacterData m) :
    Parabolic.sumBy W.weights W.mult ≤ 2^(m*(2*m+1)) := by
  let roots := pairs (2*m+1)
  have factor (p : ℕ × ℕ) (hp : p ∈ roots) : numerator m p ≤ 2*span p := by
    have hv := pair_valid hp
    simp only [numerator, span, lambdaCoord]
    repeat' split <;> omega
  have products (xs : List (ℕ × ℕ)) (h : ∀p ∈ xs, p ∈ roots) :
      0 < prodBy xs span ∧ prodBy xs (numerator m) ≤ 2^xs.length * prodBy xs span := by
    induction xs with
    | nil => simp [prodBy]
    | cons p xs ih =>
      have hp := h p (by simp)
      have k := pair_valid hp
      have positive : 0 < span p := by unfold span; omega
      obtain ⟨pos,le⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have step := Nat.mul_le_mul (factor p hp) le
      simp only [prodBy, List.length_cons, pow_succ]
      exact ⟨Nat.mul_pos positive pos, by nlinarith only [step]⟩
  obtain ⟨positive,le⟩ := products roots (fun _ h => h)
  rw [← W.weyl] at le
  exact Nat.le_of_mul_le_mul_right (by simpa [roots,pairs_number] using le) positive

/-- Split a finite Laurent column into its multiset of integer degrees. -/
private def degrees (p : WeightedExponents) : List ℤ :=
  p.flatMap (fun t => List.replicate t.2 t.1)

private theorem degree_count (p : WeightedExponents) (d : ℤ) :
    (degrees p).count d = Parabolic.coeff p d := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨e,w⟩ := t
    simp only [degrees, List.flatMap_cons, List.count_append, List.count_replicate,
      Parabolic.coeff, Parabolic.sumBy] at *
    by_cases he : e = d
    · subst d; simp [ih]
    · simp [he, ih]

private theorem degree_length (p : WeightedExponents) : (degrees p).length = totalWeight p := by
  induction p with
  | nil => rfl
  | cons t p ih => simpa [degrees,totalWeight] using ih

/-- §7G: at the greatest element of the double coset the complete ordinary
KL column at row w₀ has total multiplicity dim V(λ)₀, at most 2^a. -/
theorem longest_sum (hm : 2 ≤ m) (D : KLWindows m) (K : ℕ → ℕ)
    (spherical : NR_spherical D K) (W : CharacterData m) (S : RootStrings m W)
    (F : Kostant.Formulas m W K) (top : Window (2*m+1)) (ht : Greatest m top) :
    totalWeight (D.standard top D.longest) = zeroDim W ∧ zeroDim W ≤ 2^(m*(2*m+1)) := by
  obtain ⟨l,hist,size,_⟩ := Kostant.charge_profile m W K F S
  have nz : zeroDim W ≠ 0 := by
    intro hz
    have h := zero_bound m hm W
    simp [hz] at h
  have someCharge : ∃ j, K j ≠ 0 := by
    cases l with
    | nil => simp_all
    | cons j l => exact ⟨j, by rw [←hist]; simp⟩
  obtain ⟨j,hj⟩ := someCharge
  let gap : ℤ := (D.coxLength top : ℤ) - D.coxLength D.longest
  have parity : gap % 2 = 0 := by
    have h := spherical top ht j
    rw [D.normalization] at h
    change normalizeCoeff _ gap _ = _ at h
    unfold normalizeCoeff at h
    split at h <;> omega
  have distinct : D.longest ≠ top := by
    obtain ⟨u,v,e⟩ := ht.1
    rw [D.longest_eq,e]
    intro eq
    let i : Fin (2*m+1) := ⟨0, by omega⟩
    have none := congrArg (fun w : Window (2*m+1) => w.winding (v.g i)) eq
    simp [finiteElement,left,right,translation,v.fg,lambda,i,show 0≠2*m by omega] at none
    omega
  let twice := fun j : ℕ => 2*(j:ℤ)
  have inj : Function.Injective twice := by intro a b e; dsimp [twice] at e; omega
  have perm : (degrees (D.standard top D.longest)).Perm (l.map twice) := by
    apply List.perm_iff_count.mpr
    intro d
    rw [degree_count]
    by_cases even : ∃j, twice j = d
    · obtain ⟨q,rfl⟩ := even
      rw [List.count_map_of_injective _ _ inj, hist]
      exact spherical top ht q
    · have absent : d ∉ l.map twice := fun h => by obtain ⟨q,_,hq⟩ := List.mem_map.mp h; exact even ⟨q,hq⟩
      rw [List.count_eq_zero_of_not_mem absent]
      by_cases neg : d < 0
      · exact D.strict top D.longest distinct d (by omega)
      · rw [D.normalization]
        change normalizeCoeff _ gap d = 0
        unfold normalizeCoeff
        split
        · exact False.elim (even ⟨(d/2).toNat, by dsimp [twice]; omega⟩)
        · rfl
  have card := perm.length_eq
  rw [degree_length,List.length_map,size] at card
  refine ⟨card,?_⟩
  have zeroWeight : List.replicate (2*m+1) (0 : ℤ) ∈ W.weights := (W.complete _).mp (Nat.pos_of_ne_zero nz)
  have term (xs : List (List ℤ)) (mem : List.replicate (2*m+1) (0 : ℤ) ∈ xs) : zeroDim W ≤ Parabolic.sumBy xs W.mult := by
    induction xs with
    | nil => simp at mem
    | cons x xs ih =>
      rcases List.mem_cons.mp mem with e|tail
      · subst x; simp [zeroDim,Parabolic.sumBy]
      · change _ ≤ _ + _; exact le_trans (ih tail) (Nat.le_add_left _ _)
  exact (term W.weights zeroWeight).trans (dimension_upper hm W)

/-- The witness to optimality lies among the right-maximal columns of
Theorem 1E.3. Each individual coefficient is bounded by the same total. -/
theorem longest_witness (hm : 2 ≤ m) (D : KLWindows m) (K : ℕ → ℕ)
    (spherical : NR_spherical D K) (W : CharacterData m) (S : RootStrings m W)
    (F : Kostant.Formulas m W K) :
    ∃ top, Greatest m top ∧ (∀g, Bruhat (right top g) top) ∧
      totalWeight (D.standard top D.longest) = zeroDim W ∧
      ∀d, normalizeCoeff (D.polynomial D.longest top) ((D.coxLength top : ℤ)-D.coxLength D.longest) d ≤ 2^(m*(2*m+1)) := by
  obtain ⟨top,mem,greatest⟩ := D.double_maximum (translation m)
  have ht : Greatest m top := ⟨mem,greatest⟩
  obtain ⟨mass,cap⟩ := longest_sum hm D K spherical W S F top ht
  refine ⟨top,ht,?_,mass,?_⟩
  · intro g
    apply ht.2
    obtain ⟨x,y,e⟩ := ht.1
    refine ⟨x,y.mul g,?_⟩
    rw [e]; apply Window.ext_data <;> intro i <;> rfl
  · intro d
    rw [← D.normalization, ←degree_count]
    have count := List.count_le_length (l:=degrees (D.standard top D.longest)) (a:=d)
    rw [degree_length,mass] at count
    exact count.trans cap

end MuThree.Application.AffineOptimality
