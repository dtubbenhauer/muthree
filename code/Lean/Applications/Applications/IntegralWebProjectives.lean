import Applications.GradedWords
import Applications.WordKaroubi
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! Integral signed-web projectives in Lemma 4C.1. In the source,
objects are direct summands of finite sums of grading shifts of the
regular cyclotomic module. In the target they are summands in the
additive signed web category. All constructions use actual morphisms. -/
noncomputable section
namespace MuThree.Application.IntegralWebProjectives
open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents GradedWords
variable {R S : Type} [Ring R] [Ring S]

structure ShiftWord (G : Grading R) where
  degree : ℤ

private def hom {G : Grading R} (a b : ShiftWord G) := G.part (a.degree-b.degree)

private def prod {G : Grading R} {a b c : ShiftWord G} (u : hom a b) (v : hom b c) : hom a c :=
  ⟨v.1*u.1,by unfold hom; convert G.mul _ _ _ _ v.2 u.2 using 2; abel⟩

instance (G : Grading R) : Category (ShiftWord G) where
  Hom := fun a b=> ↥(hom a b)
  id a := ⟨1,by simpa [hom] using G.one⟩
  comp u v := prod u v
  id_comp f := Subtype.ext (mul_one _)
  comp_id f := Subtype.ext (one_mul _)
  assoc u v w := Subtype.ext (mul_assoc _ _ _).symm

instance (G : Grading R) : Preadditive (ShiftWord G) where
  homGroup X Y := inferInstanceAs (AddCommGroup ↥(hom X Y))
  add_comp _ _ _ u v w := Subtype.ext (mul_add w.1 u.1 v.1)
  comp_add _ _ _ u v w := Subtype.ext (add_mul v.1 w.1 u.1)

/-- The graded endomorphism ring of the integral lowering-word sum T.
Identifying a degree a-b endomorphism with a degree-zero morphism
T[a]→T[b] is the definition of total graded End. -/
structure ShiftedEnd (D : Type) [Category.{0} D] [Preadditive D] (G : Grading R) where
  shift : ℤ → D
  identify (a b : ℤ) : G.part (a-b) ≃+ (shift a ⟶ shift b)
  one (a : ℤ) : identify a a ⟨1,by simpa using G.one⟩=𝟙 _
  compose (a b c : ShiftWord G) (u : hom a b) (v : hom b c) :
    identify _ _ (prod u v)=identify _ _ u ≫ identify _ _ v

def shifted {D : Type} [Category.{0} D] [Preadditive D] {G : Grading R} (H : ShiftedEnd D G) :
    ShiftWord G ⥤ D where
  obj X := H.shift X.degree
  map {X Y} f := H.identify X.degree Y.degree f
  map_id X := H.one X.degree
  map_comp {X Y Z} f g := H.compose X Y Z f g

instance {D : Type} [Category.{0} D] [Preadditive D] {G : Grading R} (H : ShiftedEnd D G) :
    (shifted H).Additive where
  map_add {X Y f g} := (H.identify X.degree Y.degree).map_add f g

instance {D : Type} [Category.{0} D] [Preadditive D] {G : Grading R} (H : ShiftedEnd D G) :
    (shifted H).Full := ⟨fun {_ _}=> (H.identify _ _).surjective⟩
instance {D : Type} [Category.{0} D] [Preadditive D] {G : Grading R} (H : ShiftedEnd D G) :
    (shifted H).Faithful := ⟨fun {_ _}=> (H.identify _ _).injective⟩

def move {G : Grading R} {H : Grading S} (e : R ≃+* S)
    (forward : preserves G H e) (_back : preserves H G e.symm) : ShiftWord G ⥤ ShiftWord H where
  obj a := ⟨a.degree⟩
  map u := ⟨e u.1,forward _ _ u.2⟩
  map_id _ := Subtype.ext (map_one e)
  map_comp u v := Subtype.ext (map_mul e v.1 u.1)

instance moved_add {G : Grading R} {H : Grading S} (e : R ≃+* S)
    (h : preserves G H e) (k : preserves H G e.symm) : (move e h k).Additive where
  map_add {_ _ u v} := Subtype.ext (map_add e u.1 v.1)

instance moved_full {G : Grading R} {H : Grading S} (e : R ≃+* S)
    (h : preserves G H e) (k : preserves H G e.symm) : (move e h k).Full where
  map_surjective {_ _} v := ⟨⟨e.symm v.1,k _ _ v.2⟩,Subtype.ext (e.apply_symm_apply _)⟩

instance moved_faithful {G : Grading R} {H : Grading S} (e : R ≃+* S)
    (h : preserves G H e) (k : preserves H G e.symm) : (move e h k).Faithful where
  map_injective eqn := Subtype.ext (e.injective (congrArg Subtype.val eqn))

variable {C D : Type} [Category.{0} C] [Category.{0} D] [Preadditive C] [Preadditive D] [HasFiniteBiproducts D]

instance matrices_full (F : C ⥤ D) [F.Additive] [F.Full] : (Mat_.lift F).Full where
  map_surjective {X Y} a := by
    let h := biproduct.components a
    refine ⟨(fun i j=>F.preimage (h i j)),?_⟩
    change biproduct.matrix (fun i j=> F.map (F.preimage (h i j)))=a
    simp [h]
instance matrices_faithful (F : C ⥤ D) [F.Additive] [F.Faithful] : (Mat_.lift F).Faithful where
  map_injective {X Y} {a b} h := by
    funext i j
    apply F.map_injective
    have eqn := congrArg (fun f => biproduct.components f i j) h
    simpa [Mat_.lift] using eqn

/-- The finite list of integral composites in WordGeneration.word_generation
is one actual biproduct retraction, with arbitrary grading shifts. -/
theorem retract_sum (F : C ⥤ D) [F.Additive] (X : D)
    (terms : List (End X)) (sum : terms.sum=𝟙 X)
    (each : ∀t∈terms, t∈WordGeneration.through X F.obj) :
    ∃ A : Mat_ C, ∃i : X ⟶ (Mat_.lift F).obj A, ∃p : (Mat_.lift F).obj A ⟶ X,i ≫ p=𝟙 X := by
  choose A u v eqn using fun j : Fin terms.length => each (terms.get j) (List.get_mem _ _)
  let objects : Mat_ C := ⟨Fin terms.length,A⟩
  refine ⟨objects,biproduct.lift u,biproduct.desc v,?_⟩
  rw [biproduct.lift_desc]
  simp only [eqn]
  have values : List.ofFn terms.get=terms := List.ofFn_get _
  rw [←Fin.sum_ofFn,values,sum]

/-- The actual integral signed web Karoubi envelope and cyclotomic graded
projectives. Hom and essential surjectivity are proved using the matrix
functor and the finite integral retractions, including a new projector on
any finite signed web sum. -/
def projectives {G : Grading R} {H : Grading S} (e : R ≃+* S)
    (forward : preserves G H e) (back : preserves H G e.symm) (target : ShiftedEnd D H)
    (generates : ∀X : D, ∃ terms : List (End X), terms.sum=𝟙 X ∧
      ∀t∈terms, t∈WordGeneration.through X target.shift) :
    Karoubi (Mat_ (ShiftWord G)) ≌ Karoubi D := by
  let F := move e forward back ⋙ shifted target
  apply WordKaroubi.equivalent (Mat_.lift F)
  intro X
  obtain ⟨terms,sum,each⟩ := generates X
  apply retract_sum F X terms sum
  intro a ha
  obtain ⟨d,u,v,eq⟩ := each a ha
  exact ⟨⟨d⟩,u,v,eq⟩

end MuThree.Application.IntegralWebProjectives
