import Std

namespace MuThree.Order
open Lean.Grind
attribute [local instance] Semiring.natCast

/-- Multiplication in the basis (1,z), where z²=λz. -/
def mul [CommRing F] (l : F) (x y : F × F) : F × F :=
  (x.1*y.1,x.1*y.2+x.2*y.1+l*x.2*y.2)

def ev [CommRing F] (l : F) (x : F × F) : F × F := (x.1+l*x.2,x.1)

theorem ev_mul [CommRing F] (l : F) (x y : F×F) :
    ev l (mul l x y) = ((ev l x).1*(ev l y).1,(ev l x).2*(ev l y).2) := by
  apply Prod.ext <;> simp only [ev,mul] <;> grind

def lift [Field F] (l : F) (x : F × F) : F × F := (x.2,(x.1-x.2)*l⁻¹)

theorem ev_lift [Field F] (hl : l≠(0:F)) (x : F×F) : ev l (lift l x) = x := by
  have := Field.mul_inv_cancel hl
  apply Prod.ext <;> simp only [ev,lift] <;> grind

theorem lift_ev [Field F] (hl : l≠(0:F)) (x : F×F) : lift l (ev l x) = x := by
  have := Field.mul_inv_cancel hl
  apply Prod.ext <;> simp only [ev,lift] <;> grind

private theorem field_idem [Field F] (x : F) (h : x*x=x) : x=0 ∨ x=1 := by
  by_cases hx : x=0
  · exact Or.inl hx
  · have := Field.mul_inv_cancel hx
    have e := congrArg (fun y : F => y*x⁻¹) h
    exact Or.inr (by grind)

/-- The dual-number fiber has only the trivial idempotents, including in
characteristic two. -/
theorem dual_idempotents [Field F] (x : F×F) :
    mul 0 x x = x ↔ x=(0,0) ∨ x=(1,0) := by
  obtain ⟨a,b⟩ := x
  constructor
  · intro h
    have ha : a*a=a := congrArg Prod.fst h
    have hb := congrArg Prod.snd h
    change a*b+b*a+0*b*b=b at hb
    rcases field_idem a ha with rfl|rfl
    · left; congr 1; grind
    · right; congr 1; grind
  · rintro (h|h) <;> cases h <;> apply Prod.ext <;> simp only [mul] <;> grind

theorem product_idempotents [Field F] (l : F) (nonzero : l≠0) (x : F×F) :
    mul l x x = x ↔
      ((ev l x).1=0 ∨ (ev l x).1=1) ∧ ((ev l x).2=0 ∨ (ev l x).2=1) := by
  constructor
  · intro h
    have e := ev_mul l x x
    rw [h] at e
    exact ⟨field_idem _ (congrArg Prod.fst e.symm),field_idem _ (congrArg Prod.snd e.symm)⟩
  · rintro ⟨ha,hb⟩
    have he : ev l (mul l x x) = ev l x := by
      rw [ev_mul]
      apply Prod.ext <;> rcases ha with h|h <;> rcases hb with k|k <;> simp_all <;> grind
    simpa only [lift_ev nonzero] using congrArg (lift l) he

/-- The divisibility test for the algebra in Lemmas 3E.1 and 3G.3,
expressed as existence of a nontrivial degree-zero idempotent in this order. -/
theorem divisor_test (F : Type) [Field F] (p : Nat) [IsCharP F p] (n : Nat) :
    (∃ x : F×F, mul (n:F) x x=x ∧ x≠(0,0) ∧ x≠(1,0)) ↔ ¬ p ∣ n := by
  have hz : (n:F)=0 ↔ p ∣ n := (IsCharP.natCast_eq_zero_iff (α:=F) p n).trans Nat.dvd_iff_mod_eq_zero.symm
  constructor
  · rintro ⟨x,hm,h₀,h₁⟩ hd
    rw [hz.mpr hd] at hm
    rcases (dual_idempotents x).mp hm with h|h
    · exact h₀ h
    · exact h₁ h
  · intro hd
    have hn : (n:F)≠0 := fun eq => hd (hz.mp eq)
    let x := lift (n:F) (1,0)
    have e : ev (n:F) x=(1,0) := ev_lift hn _
    refine ⟨x,(product_idempotents _ hn _).mpr (by rw [e]; simp),?_,?_⟩
    · intro eq
      rw [eq] at e
      have z := congrArg Prod.fst e
      change 0+(n:F)*0=1 at z
      exact Field.zero_ne_one (α:=F) (by grind)
    · intro eq
      rw [eq] at e
      exact Field.zero_ne_one (congrArg Prod.snd e).symm

end MuThree.Order
