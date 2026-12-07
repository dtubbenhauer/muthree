import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
import Mathlib.CategoryTheory.Abelian.Basic

/-! Graded projective covers and their lifts, used in the two partial-flag
comparison of main.tex 1734–1744. All arrows are degree zero in the graded
category. The common head may have any self-dual grading normalization. -/
noncomputable section
namespace MuThree.Application.FlagCoverLifts
open CategoryTheory

variable {E D : Type} [Category.{0} E] [Category.{0} D]

/-- The defining essential epimorphism of a projective cover. -/
structure Cover (P S : E) where
  head : P ⟶ S
  [projective : Projective P]
  [epi : Epi head]
  essential {T : E} (f : T ⟶ P) : Epi (f ≫ head) → Epi f
attribute [instance] Cover.projective Cover.epi

/-- Two projective covers of the same (graded) simple are isomorphic.
The comparison is a lift of the identity of their common head. -/
def Cover.iso {P Q S : E} (A : Cover P S) (B : Cover Q S) : P ≅ Q := by
  letI : Projective P := A.projective
  letI : Projective Q := B.projective
  let f := Projective.factorThru A.head B.head
  have hf : f ≫ B.head = A.head := Projective.factorThru_comp _ _
  letI : Epi f := B.essential f (hf ▸ A.epi)
  let g := Projective.factorThru (𝟙 Q) f
  have hg : g ≫ f = 𝟙 Q := Projective.factorThru_comp _ _
  have gh : g ≫ A.head = B.head := by rw [←hf,←Category.assoc,hg,Category.id_comp]
  letI : Epi g := A.essential g (gh ▸ B.epi)
  refine ⟨f,g,(cancel_epi g).mp ?_,hg⟩
  rw [←Category.assoc,hg,Category.id_comp,Category.comp_id]

/-- Reduction of integral finite projectives is full on their morphisms,
and reflects isomorphisms by Nakayama. Two particular residue covers
can then be compared via their simple head, before lifting any map. -/
structure Over (X Y : D) where
  residue : Type
  [category : Category.{0} residue]
  reduce : D ⥤ residue
  [full : reduce.Full]
  nakayama {A B : D} (f : A ⟶ B) : IsIso (reduce.map f) → IsIso f
  simple : residue
  first : Cover (reduce.obj X) simple
  second : Cover (reduce.obj Y) simple
attribute [instance] Over.category Over.full

def Over.iso {X Y : D} (A : Over X Y) : X ≅ Y := by
  let e := A.first.iso A.second
  let f := A.reduce.preimage e.hom
  have eqn : A.reduce.map f = e.hom := by simp [f]
  haveI : IsIso f := A.nakayama f (eqn ▸ e.isIso_hom)
  exact asIso f

/-- For an algebra quotient, inflation is faithful exact and scalar
extension is its left adjoint. The unit on P is its surjection to P/JP.
If a head already lives over the quotient, the ordinary transpose of
its original graded cover is again an essential projective cover. -/
def Cover.quotient {C B : Type} [Category.{0} C] [Abelian C] [Category.{0} B]
    (Q : C ⥤ B) (G : B ⥤ C) [G.PreservesEpimorphisms] [G.ReflectsEpimorphisms]
    (adj : Q ⊣ G) {P : C} {S : B} (A : Cover P (G.obj S)) [Epi (adj.unit.app P)] :
    Cover (Q.obj P) S := by
  let h : Q.obj P ⟶ S := (adj.homEquiv P S).symm A.head
  let u := adj.unit.app P
  have hh : u ≫ G.map h = A.head := by
    change adj.unit.app P ≫ G.map ((adj.homEquiv P S).symm A.head)=_
    exact (adj.homEquiv P S).apply_symm_apply _
  letI : Epi u := inferInstanceAs (Epi (adj.unit.app P))
  letI : Epi (u ≫ G.map h) := hh ▸ A.epi
  letI : Epi (G.map h) := epi_of_epi u (G.map h)
  refine {head:=h,projective:=adj.map_projective P A.projective,epi:=G.epi_of_epi_map inferInstance,essential:=?_}
  intro Z f epi
  letI : Epi (f ≫ h) := epi
  let v := G.map f
  haveI : Epi (v ≫ G.map h) := by
    change Epi (G.map f ≫ G.map h)
    rw [←G.map_comp]
    infer_instance
  let a := Limits.pullback.fst u v
  let b := Limits.pullback.snd u v
  have sq : a ≫ u=b ≫ v := Limits.pullback.condition
  letI : Epi b := inferInstanceAs (Epi (Limits.pullback.snd u v))
  have fac : a ≫ A.head=b ≫ (v ≫ G.map h) := by rw [←hh,←Category.assoc,sq,Category.assoc]
  letI : Epi (a ≫ A.head) := fac ▸ (inferInstance : Epi (b ≫ (v ≫ G.map h)))
  letI : Epi a := A.essential a inferInstance
  haveI : Epi (b ≫ v) := sq ▸ (inferInstance : Epi (a ≫ u))
  exact G.epi_of_epi_map (epi_of_epi b v)

end MuThree.Application.FlagCoverLifts
