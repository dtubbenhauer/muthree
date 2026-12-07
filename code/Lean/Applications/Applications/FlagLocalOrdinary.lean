import Applications.FlagLocalGeneric
import Mathlib.Tactic

/-! Recover the single generic closed-cell summand required for the
rank estimate of Lemma 4F.1 from the full-flag *graded* coefficient.
Perverse orthogonality is applied only to ordinary simples on the open
subvariety Y and never to distinct modular parity sheaves. -/
noncomputable section
namespace MuThree.Application.FlagLocalGeneric
open CategoryTheory Limits FlagTransfer

variable {I C K E k : Type} [DecidableEq I] [Category.{0} C] [Category.{0} K]
  [Preadditive K] [HasFiniteBiproducts K] [Category.{0} E] [Preadditive E] [HasFiniteBiproducts E]
  [Field k] [Linear k E]

/-- Restriction of rational IC complexes to an open union of strata sends them
to zero or to the corresponding ordinary simple perverse IC. Distinct simples
have vanishing degree-zero Hom, and negative perverse Ext groups vanish. -/
structure OpenIC (A : Characters I C K) (x : I) (T : E) where
  restrict : K ⥤ E
  [additive : restrict.Additive]
  closed : restrict.obj (A.IC x 0) ≅ T
  schur (a : End T) : ∃c : k,a=c • 𝟙 T
  nonzero : 𝟙 T≠0
  negative (i d) (h : d<0) (f : T⟶restrict.obj (A.IC i d)) : f=0
  positive (i d) (h : 0<d) (f : restrict.obj (A.IC i d)⟶T) : f=0
  distinct (i) (h : i≠x) (f : T⟶restrict.obj (A.IC i 0)) : f=0
attribute [instance] OpenIC.additive

/-- The unit coefficient counts precisely one unshifted lower IC globally.
After restricting to Y the other shifts and labels cannot contribute a
retraction onto the closed-cell simple. -/
def generic_at_cell (A : Characters I C K) (x w : I) (T V : E)
    (U : OpenIC (k:=k) A x T) (base : V ≅ U.restrict.obj (A.generic.obj (A.parity w)))
    (one : coeff A w x 0=1) : Generic (K:=k) T V := by
  let N := (A.split w).choose
  let label := (A.split w).choose_spec.choose
  let shift := (A.split w).choose_spec.choose_spec.choose
  let e := (A.split w).choose_spec.choose_spec.choose_spec.some
  let indexes := Finset.univ.filter (fun j : Fin N=>label j=x ∧ shift j=0)
  have count : indexes.card=1 := by
    unfold coeff at one
    rw [A.iso _ _ e,A.sum] at one
    simpa [indexes,Finset.sum_boole,A.basis] using one
  let i := (Finset.card_eq_one.mp count).choose
  have singleton : indexes={i} := (Finset.card_eq_one.mp count).choose_spec
  have isSelected (j : Fin N) : label j=x ∧ shift j=0 ↔ j=i := by
    have h : j∈indexes ↔ j=i := by rw [singleton,Finset.mem_singleton]
    simpa [indexes] using h
  have yes := (isSelected i).mpr rfl
  let family := fun j : Fin N=>A.IC (label j) (shift j)
  refine ⟨N,(fun j=>U.restrict.obj (family j)),base ≪≫ U.restrict.mapIso e ≪≫ U.restrict.mapBiproduct family,i,?_,?_,U.schur,U.nonzero⟩
  · change U.restrict.obj (A.IC (label i) (shift i)) ≅ T
    rw [yes.1,yes.2]; exact U.closed
  · intro j ne
    rcases lt_trichotomy (shift j) 0 with lt|eq|gt
    · exact Or.inl (U.negative _ _ lt)
    · have other : label j≠x := fun same=>ne ((isSelected j).mp ⟨same,eq⟩)
      left
      change ∀a : T⟶U.restrict.obj (A.IC (label j) (shift j)),a=0
      rw [eq]
      exact U.distinct _ other
    · exact Or.inr (U.positive _ _ gt)

end MuThree.Application.FlagLocalGeneric
