import WebMu.LaurentProofs

/-! Sections 2D, 3C and 3G. Sparse Laurent arithmetic for the prism cut
and the boundary digons. A cell of perimeter 6+2k contributes its prism
divided by the tripod closure [2][3]. -/
namespace MuThree.Prisms
open WebMu WebMu.Laurent

def Bounded (p : Laurent) (d : Int) : Prop := ∀ t ∈ p, t.1 ≤ d
def Monic (p : Laurent) (d : Int) : Prop := Bounded p d ∧ coeff p d = 1

private theorem cons_bound {t : Int × Int} {p : Laurent} {d : Int} :
    Bounded (t::p) d ↔ t.1 ≤ d ∧ Bounded p d := by simp [Bounded]

theorem bounded_add (p q : Laurent) (d : Int) (hp : Bounded p d) (hq : Bounded q d) :
    Bounded (add p q) d := by
  induction p,q using add.induct with
  | case1 q => simpa [add] using hq
  | case2 p => simpa [add] using hp
  | case3 i a ps j b qs hij ih =>
    simpa only [add,if_pos hij,cons_bound] using
      And.intro (cons_bound.mp hp).1 (ih (cons_bound.mp hp).2 hq)
  | case4 i a ps j b qs hij hji ih =>
    simpa only [add,if_neg hij,if_pos hji,cons_bound] using
      And.intro (cons_bound.mp hq).1 (ih hp (cons_bound.mp hq).2)
  | case5 i a ps j b qs hij hji hz ih =>
    simpa only [add,if_neg hij,if_neg hji,if_pos hz] using
      ih (cons_bound.mp hp).2 (cons_bound.mp hq).2
  | case6 i a ps j b qs hij hji hz ih =>
    simpa only [add,if_neg hij,if_neg hji,if_neg hz,cons_bound] using
      And.intro (cons_bound.mp hp).1 (ih (cons_bound.mp hp).2 (cons_bound.mp hq).2)

theorem zero_above (p : Laurent) (h : Bounded p d) (hi : d < k) : coeff p k = 0 := by
  induction p with
  | nil => rfl
  | cons term rest ih =>
    obtain ⟨e,c⟩ := term
    obtain ⟨hd,hr⟩ := cons_bound.mp h
    change e ≤ d at hd
    simp [coeff,show e ≠ k by omega,ih hr]

theorem bounded_mul (p q : Laurent) (hp : Bounded p d) (hq : Bounded q e) :
    Bounded (mul p q) (d+e) := by
  induction p with
  | nil => simp [mul,Bounded]
  | cons term rest ih =>
    obtain ⟨i,c⟩ := term
    obtain ⟨hd,hr⟩ := cons_bound.mp hp
    apply bounded_add _ _ _ _ (ih hr)
    intro t ht
    by_cases hc : c == 0
    · simp [shiftScale,hc] at ht
    · simp [shiftScale,hc] at ht
      obtain ⟨j,a,hq',rfl⟩ := ht
      have hu := hq (j,a) hq'
      change i ≤ d at hd
      change j ≤ e at hu
      change j+i ≤ d+e
      omega

theorem top_mul (p q : Laurent) (hp : Bounded p d) (hq : Bounded q e) :
    coeff (mul p q) (d+e) = coeff p d * coeff q e := by
  induction p with
  | nil => simp [mul,coeff]
  | cons term rest ih =>
    obtain ⟨i,c⟩ := term
    obtain ⟨hd,hr⟩ := cons_bound.mp hp
    change i ≤ d at hd
    simp only [mul,coeff_add,coeff_shiftScale,coeff,ih hr]
    by_cases h : i=d
    · subst i
      simp only [show d+e-d=e by omega,Int.add_mul]
      grind
    · have u := zero_above q hq (show e<d+e-i by omega)
      simp [h,u]

theorem monic_mul {p q : Laurent} (hp : Monic p d) (hq : Monic q e) :
    Monic (mul p q) (d+e) :=
  ⟨bounded_mul _ _ hp.1 hq.1,by rw [top_mul _ _ hp.1 hq.1,hp.2,hq.2]; decide⟩

def two : Laurent := [(-1,1),(1,1)]
def three : Laurent := [(-2,1),(0,1),(2,1)]
theorem two_top : Monic two 1 := by simp [Monic,Bounded,two,coeff]
theorem three_top : Monic three 2 := by simp [Monic,Bounded,three,coeff]

theorem two_power (n : Nat) : Monic (pow two n) n := by
  induction n with
  | zero => simp [pow,one,monomial,Monic,Bounded,coeff]
  | succ n ih =>
    simpa [pow,Int.add_comm] using monic_mul two_top ih

theorem monic_add_lower {p q : Laurent} (hp : Bounded p d)
    (hq : Monic q e) (hlt : d<e) : Monic (add p q) e :=
  ⟨bounded_add _ _ _ (fun t ht => Int.le_trans (hp t ht) (Int.le_of_lt hlt)) hq.1,by
    rw [coeff_add,zero_above p hp hlt,hq.2]; decide⟩

def normalizedPrism : Nat → Laurent
  | 0 => add (add two two) (pow two 3)
  | k+1 => add (normalizedPrism k) (pow two (5+2*k))

theorem prism_factor (k : Nat) : Monic (normalizedPrism k) (3+2*(k:Int)) := by
  induction k with
  | zero =>
    exact monic_add_lower (bounded_add _ _ _ two_top.1 two_top.1) (two_power 3) (by decide)
  | succ k ih =>
    have h := monic_add_lower ih.1 (two_power (5+2*k)) (by omega)
    rw [show 3+2*((k+1:Nat):Int) = (5+2*k:Nat) by omega]
    exact h

def marks (cells : List Nat) : Nat := 3 + ((cells.map fun k => 3+2*k).sum)
def core (cells : List Nat) : Laurent :=
  (cells.map normalizedPrism).foldr mul (mul two three)

def mixedClosure (cells : List Nat) : Laurent := mul (pow two (marks cells)) (core cells)

theorem core_monic (cells : List Nat) : Monic (core cells) (marks cells) := by
  induction cells with
  | nil => exact monic_mul two_top three_top
  | cons k ks ih =>
    have h := monic_mul (prism_factor k) ih
    change Monic (mul (normalizedPrism k) (core ks)) _
    rw [show ((marks (k::ks)):Int) = 3+2*(k:Int)+(marks ks:Int) by simp [marks]; omega]
    exact h

/-- Exact leading term of the full cell product from the tripod cuts,
including all boundary digons. -/
theorem mixed_closure_monic (cells : List Nat) : Monic (mixedClosure cells) (2*(marks cells:Int)) := by
  have h := monic_mul (two_power (marks cells)) (core_monic cells)
  rw [show 2*(marks cells:Int) = (marks cells:Int)+(marks cells:Int) by omega]
  exact h

end MuThree.Prisms
