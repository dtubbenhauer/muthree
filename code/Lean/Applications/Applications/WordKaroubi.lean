import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Equivalence
import Mathlib.Tactic

/-! Morita step in Lemma 4C.1: a full and faithful functor on words extends
to their idempotent completions. Surjectivity up to isomorphism follows
from actual factorizations of integral web identities through sums of words. -/
noncomputable section
namespace MuThree.Application.WordKaroubi
open CategoryTheory Idempotents
variable {C D E : Type*} [Category.{0} C] [Category.{0} D] [Category.{0} E]

def extend (F : C ⥤ D) : Karoubi C ⥤ Karoubi D where
  obj X := ⟨F.obj X.X,F.map X.p,by simpa only [F.map_comp] using F.congr_map X.idem⟩
  map a := ⟨F.map a.f,by simpa only [F.map_comp] using F.congr_map a.comm⟩

/-- If an idempotent X is presented in the target, first enclose its underlying
object in a word object and pull back the sandwiched idempotent. Thus arbitrary
new summands after base change are allowed. -/
def equivalent (F : C ⥤ D) [F.Full] [F.Faithful]
    (generates : ∀ X : D, ∃ W : C, ∃ i : X ⟶ F.obj W, ∃ p : F.obj W ⟶ X, i ≫ p=𝟙 X) :
    Karoubi C ≌ Karoubi D := by
  let L := extend F
  letI : L.Faithful := ⟨by
    intro X Y a b same
    apply Karoubi.hom_ext
    exact F.map_injective (congrArg Karoubi.Hom.f same)⟩
  letI : L.Full := ⟨by
    intro X Y b
    let a := F.preimage b.f
    have eqn : F.map a=b.f := F.map_preimage _
    have corner : X.p ≫ a ≫ Y.p=a := by
      apply F.map_injective
      simp only [F.map_comp,eqn]
      exact b.comm
    exact ⟨⟨a,corner⟩,Karoubi.hom_ext _ _ eqn⟩⟩
  letI : L.EssSurj := ⟨by
    intro Z
    obtain ⟨W,i,p,sec⟩ := generates Z.X
    let b := p ≫ Z.p ≫ i
    let e := F.preimage b
    have eqn : F.map e=b := F.map_preimage _
    have commute : i ≫ p ≫ Z.p=Z.p := by rw [←Category.assoc,sec,Category.id_comp]
    have middle : i ≫ b = Z.p ≫ i := by simp only [b,←Category.assoc,sec,Category.id_comp]
    have idem : e ≫ e = e := by
      apply F.map_injective
      rw [F.map_comp,eqn]
      change (p ≫ Z.p ≫ i) ≫ b = p ≫ Z.p ≫ i
      simp [Category.assoc,middle]
    let A : Karoubi C := ⟨W,e,idem⟩
    refine ⟨A,⟨{
      hom := ⟨p ≫ Z.p,?_⟩
      inv := ⟨Z.p ≫ i,?_⟩
      hom_inv_id := ?_
      inv_hom_id := ?_ }⟩⟩
    · change F.map e ≫ (p ≫ Z.p) ≫ Z.p = p ≫ Z.p
      simp [eqn,b,Category.assoc,commute]
    · change Z.p ≫ (Z.p ≫ i) ≫ F.map e = Z.p ≫ i
      simp [eqn,Category.assoc,middle]
    · apply Karoubi.hom_ext
      change (p ≫ Z.p) ≫ Z.p ≫ i=F.map e
      simp [eqn,b,Category.assoc]
    · apply Karoubi.hom_ext
      change (Z.p ≫ i) ≫ p ≫ Z.p=Z.p
      simp [Category.assoc,commute]⟩
  letI : L.IsEquivalence := {}
  exact L.asEquivalence

/-- Coefficient change commutes with taking an arbitrary homogeneous idempotent.
The equality is on the projector and every Hom represented in its corner. -/
theorem base_change (F : C ⥤ D) (G : D ⥤ E) (P Q : Karoubi C) (a : P ⟶ Q) :
    ((extend G).obj ((extend F).obj P)).p = ((extend (F ⋙ G)).obj P).p ∧
    ((extend G).map ((extend F).map a)).f = ((extend (F ⋙ G)).map a).f := ⟨rfl,rfl⟩

end MuThree.Application.WordKaroubi
