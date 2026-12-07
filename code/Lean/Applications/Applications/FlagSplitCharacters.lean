import Applications.FlagPhysicalFamily
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.RingTheory.TensorProduct.Basic

/-! Ordinary characters over ℚ and over a splitting field in §§4C–4D.
MPT's web character is computed over ℂ.  Degree-zero Hom base change
and the rank-one local system of a rational ordinary IC give a rational
character on the entire weight.  Independently, the actual physical order
already splits at every characteristic-zero field, so its two characters
can be read directly over the field in which MPT is stated. -/
noncomputable section
namespace MuThree.Application.FlagSplitCharacters
open CategoryTheory Limits Idempotents FlagOrderMultiplicity FlagMultiplicity FlagPhysicalOrder
open scoped TensorProduct
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts preservesBinaryBiproducts_of_preservesBinaryProducts

variable {C E I : Type} [DecidableEq I] [Category.{0} C] [Preadditive C] [HasFiniteBiproducts C]
  [Category.{0} E] [Preadditive E] [HasFiniteBiproducts E]
  (K : Type) [Field K] [Algebra ℚ K] (F : Karoubi C ⥤ Karoubi E) [F.Additive]

/-- Flat scalar extension on endomorphisms. The other coordinate is the
degree-zero restriction of any shifted ordinary IC to its dense orbit:
intermediate extension is fully faithful on its rank-one constant system. -/
structure Comparison where
  ring (X : Karoubi C) : Algebra ℚ (End X)
  extend (X : Karoubi C) : letI := ring X; K ⊗[ℚ] End X ≃+* End (F.obj X)
  restrict (X : Karoubi C) (h : Indecomposable X) : letI := ring X; End X ≃ₐ[ℚ] ℚ

def Comparison.coordinate (T : Comparison K F) (X : Karoubi C) (h : Indecomposable X) :
    End (F.obj X) ≃+* K := by
  letI := T.ring X
  let change := Algebra.TensorProduct.congr (AlgEquiv.refl (R:=ℚ) (A₁:=K)) (T.restrict X h)
  exact (T.extend X).symm.trans (change.toRingEquiv.trans (Algebra.TensorProduct.rid ℚ ℚ K).toRingEquiv)

omit [F.Additive] in
theorem Comparison.indecomp (T : Comparison K F) (X : Karoubi C) (h : Indecomposable X) :
    Indecomposable (F.obj X) := by
  let e:=Comparison.coordinate K F T X h
  apply OrderCategory.indecomposable_of_idempotents
  · intro z
    change (1 : End (F.obj X))=0 at z
    exact one_ne_zero ((map_one e).symm.trans ((congrArg e z).trans (map_zero e)))
  · intro u hu
    have idem:e u*e u=e u:=by rw [←map_mul,hu]
    have z:e u*(e u-1)=0:=by rw [mul_sub,mul_one,idem,sub_self]
    rcases mul_eq_zero.mp z with z|z
    · exact Or.inl (e.injective (z.trans (map_zero e).symm))
    · exact Or.inr (e.injective ((sub_eq_zero.mp z).trans (map_one e).symm))

/-- Read the rational character by coefficient extension. Its classification
of indecomposables is a deduction from the End base change above. -/
def ordinary (T : Comparison K F) (P : Ordinary I E) : Ordinary I C where
  char X := P.char (F.obj X)
  invariant X Y eq := P.invariant _ _ ⟨F.mapIso eq.some⟩
  add X Y i d := by rw [P.invariant _ _ ⟨F.mapBiprod X Y⟩,P.add]
  simple X h := P.simple _ (Comparison.indecomp K F T X h)

/-- On a connected orbit the endomorphisms of the normalized rank-one
constant local system are ℚ. The dense restriction need only be
injective: its image contains all scalars. -/
def dense {A : Type} [Ring A] [Algebra ℚ A] (restriction : A →ₐ[ℚ] ℚ)
    (faithful : Function.Injective restriction) : A ≃ₐ[ℚ] ℚ :=
  AlgEquiv.ofBijective restriction ⟨faithful,fun q=>⟨algebraMap ℚ A q,by simp⟩⟩

/-- MPT's complex occurrence in a web descends with its actual object
under scalar change. This applies simultaneously to every signed basis web. -/
theorem own (T : Comparison K F) (P : Ordinary I E) {X : Karoubi C} {Y : Karoubi E}
    (base : F.obj X ≅ Y) {i : I} (mpt : 0<P.char Y i 0) :
    0<(ordinary K F T P).char X i 0 := by
  change 0<P.char (F.obj X) i 0
  rwa [P.invariant _ _ ⟨base⟩]

noncomputable local instance labelDec {r : ℕ} {ν : List ℕ} : DecidableEq (FlagPhysicalCut.Label r ν) := Classical.decEq _

/-- Assemble the entire signed rational basis required at the physical cut
using the complex own-term law, the signed Russell map, and base change
of the actual web objects. -/
def crystal {bs : List Bool} [Linear ℚ C] (T : Comparison K F) (P : Ordinary (FlagPhysicalCut.Label bs.length
    (MuThree.FlagLabels.weights bs)) E) {Other : Type} (object : Option Other→C)
    (complexObject : Option Other→Karoubi E) (evaluate : ∀v,F.obj ((toKaroubi C).obj (object v)) ≅ complexObject v)
    (dual : Other→FlagPhysicalFamily.DualDrawing) (name : Option Other→FlagPhysicalCut.Label bs.length (MuThree.FlagLabels.weights bs))
    (injective : Function.Injective name) (mpt : ∀v,0<P.char (complexObject v) (name v) 0)
    (russell : ∀v,(name v).val.cols=FlagMatchingTable.tableau bs.length (FlagMatchingTable.negative bs)
      ((v.elim (FlagPhysicalFamily.cups bs.length) dual).distance)) : FlagPhysicalFamily.Crystal bs where
  C:=C
  Other:=Other
  object:=object
  dual:=dual
  name:=name
  injective:=injective
  char:=ordinary K F T P
  own v:=own K F T P (evaluate v) (mpt v)
  russell:=russell

/-- The pair-specific calculation also works directly over ℂ. The same
integral through-foam supplies both maps; the saturated order computes
the ordinary character of the matching and the web without an assumption
that characteristic-zero indecomposables descend. -/
theorem physical {L : Type} [Field L] [CharZero L] {n : ℕ} (B : Pair n) (hn : n≠0)
    (M : Medium B L) (Q : Canonical M.C I) (r w : Q.Web)
    (mr : Q.object r ≅ (toKaroubi M.C).obj M.matching) (mw : Q.object w ≅ (toKaroubi M.C).obj M.web) :
    (∀a d,Q.ordinary.char ((toKaroubi M.C).obj M.matching) a d=atom (Q.label r) a d) ∧
    ∀a d,Q.ordinary.char ((toKaroubi M.C).obj M.web) a d=atom (Q.label r) a d+atom (Q.label w) a d := by
  let N:=normalized B M
  have diff : Q.label r≠Q.label w := by
    intro eq
    have iso := mr.symm ≪≫ eqToIso (congrArg Q.object (Q.injective eq)) ≪≫ mw
    obtain ⟨P,⟨p⟩,a,b,_,⟨s⟩⟩:=OrderCategory.surviving B.order.standard n B.order.sq N.change
      (Nat.cast_ne_zero.mpr hn) N.incl N.proj N.small N.large
    exact (a.2 _ _ (p.symm ≪≫ iso ≪≫ s)).elim a.1 b.1
  apply generic_web B.order.standard n (Nat.cast_ne_zero.mpr hn) B.order.sq N Q.ordinary _ _ diff
  · rw [←Q.ordinary.invariant _ _ ⟨mr⟩]; exact Q.own r
  · rw [←Q.ordinary.invariant _ _ ⟨mw⟩]; exact Q.own w

end MuThree.Application.FlagSplitCharacters
