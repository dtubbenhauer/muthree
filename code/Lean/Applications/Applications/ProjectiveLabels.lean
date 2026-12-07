import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! The reduction and quiver arguments of Lemma 4C.2. Regard the
generic and special fibre simples as modules over the integral algebra
by scalar restriction. The cyclotomic ideal acts by zero precisely on
the modules inflated from the quotient. -/
noncomputable section
namespace MuThree.Application.Labels

variable {R : Type} [Ring R]

def Killed (J : Set R) (M : ModuleCat R) := ∀ r∈J, ∀ v : M, r • v=0

/-- An actual stable lattice in a generic module, its reduction, and a
specified simple subquotient of the reduction. The diagonal constituent
is supplied by integral parity, Brauer reciprocity and unitriangularity. -/
structure Constituent (M N : ModuleCat R) where
  lattice : ModuleCat R
  inclusion : lattice →ₗ[R] M
  injective : Function.Injective inclusion
  reduction : ModuleCat R
  modp : lattice →ₗ[R] reduction
  onto : Function.Surjective modp
  submodule : Submodule R reduction
  quotient : submodule →ₗ[R] N
  factor : Function.Surjective quotient

theorem survives_reduction {M N : ModuleCat R} (w : Constituent M N) (J : Set R)
    (h : Killed J M) : Killed J N := by
  intro r hr v
  have lat (x : w.lattice) : r • x=0 := by
    apply w.injective
    rw [map_smul,map_zero,h r hr]
  have residue (x : w.reduction) : r • x=0 := by
    obtain ⟨y,rfl⟩ := w.onto x
    rw [←map_smul,lat,map_zero]
  obtain ⟨y,rfl⟩ := w.factor v
  rw [←map_smul,show r • y=0 from Subtype.ext (residue y.val),map_zero]

theorem same_labels {ι : Type} [Fintype ι] (J : Set R) (generic modular : ι → ModuleCat R)
    (G P : Finset ι) (genericLabels : ∀i,i∈G ↔ Killed J (generic i))
    (modularLabels : ∀i,i∈P ↔ Killed J (modular i))
    (diagonal : ∀i∈G, Constituent (generic i) (modular i)) (dimension : G.card=P.card) :
    G=P := by
  apply Finset.eq_of_subset_of_card_le _ dimension.ge
  intro i hi
  exact (modularLabels i).mpr (survives_reduction (diagonal i hi) J ((genericLabels i).mp hi))

/-- The summand interval [first,last] models [i,j−1] in the paper. -/
structure Interval where
  first : ℕ
  last : ℕ

def active (u : Interval) (j : ℕ) := u.first≤j ∧ j≤u.last

def toward (r a b : ℕ) := (a<r ∧ b=a+1) ∨ (r<a ∧ b+1=a)

theorem persists {u : Interval} {r a b : ℕ} (sink : active u r)
    (arrow : toward r a b) (source : active u a) : active u b := by
  unfold active at *
  rcases arrow with ⟨x,y⟩|⟨x,y⟩ <;> omega

variable {ι : Type}

abbrev At (u : ι → Interval) (a : ℕ) := {i : ι // active (u i) a}

def arrowMap (k : Type) [Field k] (u : ι → Interval) (a b : ℕ) :
    (At u a → k) →ₗ[k] (At u b → k) where
  toFun f i := if h : (u i.val).first≤a ∧ a≤(u i.val).last then f ⟨i.val,h⟩ else 0
  map_add' f g := by ext i; dsimp; split <;> simp
  map_smul' c f := by ext i; dsimp; split <;> simp

theorem all_arrows_injective (k : Type) [Field k] (u : ι → Interval) (r : ℕ)
    (rectangle : ∀i, active (u i) r) (a b : ℕ) (points : toward r a b) :
    Function.Injective (arrowMap k u a b) := by
  intro f g eqn
  funext i
  let j : At u b := ⟨i.val,persists (rectangle _) points i.property⟩
  have h := congrFun eqn j
  have hi : (u i.val).first ≤ a ∧ a ≤ (u i.val).last := i.property
  simpa [arrowMap,j,hi] using h

end MuThree.Application.Labels
