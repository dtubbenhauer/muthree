import Applications.FoamWordComparison
import Mathlib.CategoryTheory.Equivalence
import Mathlib.Tactic

/-! Graded finite projectives are homogeneous idempotent matrices on finite sums
of shifts of the regular module. Entrywise scalar change includes every new
degree-zero idempotent after specialization. Matrices act on columns of right
modules; the opposite ring model gives projectives on the left. -/
noncomputable section
namespace MuThree.Application.GradedWords
open CategoryTheory

structure Grading (R : Type) [Ring R] where
  part : ℤ → AddSubgroup R
  one : (1:R)∈part 0
  mul (d e : ℤ) (x y : R) (hx : x∈part d) (hy : y∈part e) : x*y∈part (d+e)

variable {R S T : Type} [Ring R] [Ring S] [Ring T]

def homogeneous (G : Grading R) {n m : ℕ} (a : Fin m → ℤ) (b : Fin n → ℤ) (M : Matrix (Fin n) (Fin m) R) :=
  ∀i j, M i j∈G.part (a j-b i)

theorem homogeneous_mul (G : Grading R) {m n l : ℕ} {a : Fin m → ℤ} {b : Fin n → ℤ} {c : Fin l → ℤ}
    {B : Matrix (Fin l) (Fin n) R} {A : Matrix (Fin n) (Fin m) R}
    (hb : homogeneous G b c B) (ha : homogeneous G a b A) : homogeneous G a c (B*A) := by
  intro i j
  rw [Matrix.mul_apply]
  apply AddSubgroup.sum_mem
  intro k _
  convert G.mul _ _ _ _ (hb i k) (ha k j) using 2
  abel

structure Projective (G : Grading R) where
  rank : ℕ
  shift : Fin rank → ℤ
  e : Matrix (Fin rank) (Fin rank) R
  homogeneous : homogeneous G shift shift e
  idem : e*e=e

structure Hom {G : Grading R} (X Y : Projective G) where
  matrix : Matrix (Fin Y.rank) (Fin X.rank) R
  homogeneous : homogeneous G X.shift Y.shift matrix
  target : Y.e*matrix=matrix
  source : matrix*X.e=matrix

@[ext] theorem Hom.ext {G : Grading R} {X Y : Projective G} {f g : Hom X Y} (h : f.matrix=g.matrix) : f=g := by
  cases f; cases g; congr

instance category (G : Grading R) : Category (Projective G) where
  Hom := Hom
  id X := ⟨X.e,X.homogeneous,X.idem,X.idem⟩
  comp f g := ⟨g.matrix*f.matrix,homogeneous_mul G g.homogeneous f.homogeneous,
    by rw [←Matrix.mul_assoc,g.target],by rw [Matrix.mul_assoc,f.source]⟩
  id_comp f := Hom.ext f.source
  comp_id f := Hom.ext f.target
  assoc f g h := Hom.ext (Matrix.mul_assoc _ _ _).symm

/-- The chosen homogeneous projectors detect all homogeneous elements of
the true grading. This is supplied degreewise by the graded evaluation of
KLR diagrams and the displayed integral homogeneous foam shifts. -/
def preserves (G : Grading R) (H : Grading S) (f : R →+* S) :=
  ∀d x,x∈G.part d → f x∈H.part d

def mapObj {G : Grading R} {H : Grading S} (f : R →+* S) (hf : preserves G H f)
    (X : Projective G) : Projective H where
  rank := X.rank
  shift := X.shift
  e := X.e.map f
  homogeneous i j := hf _ _ (X.homogeneous i j)
  idem := by rw [←Matrix.map_mul, X.idem]

def change {G : Grading R} {H : Grading S} (f : R →+* S) (hf : preserves G H f) : Projective G ⥤ Projective H where
  obj := mapObj f hf
  map {X Y} a := ⟨a.matrix.map f,(fun i j=>hf _ _ (a.homogeneous i j)),
    by change Y.e.map f * a.matrix.map f = _; rw [←Matrix.map_mul,a.target],
    by change a.matrix.map f * X.e.map f = _; rw [←Matrix.map_mul,a.source]⟩
  map_comp a b := Hom.ext Matrix.map_mul

private theorem recover {G : Grading R} {H : Grading S} (f : R ≃+* S)
    (hf : preserves G H f) (hb : preserves H G f.symm) (X : Projective G) :
    mapObj f.symm.toRingHom hb (mapObj f.toRingHom hf X)=X := by
  cases X
  simp [mapObj,Matrix.map_map,Function.comp_def]

/-- Both graded projective categories, including every homogeneous summand,
are equivalent under the word algebra isomorphism. -/
def equivalent {G : Grading R} {H : Grading S} (f : R ≃+* S)
    (hf : preserves G H f) (hb : preserves H G f.symm) : Projective G ≌ Projective H := by
  let F := change f.toRingHom hf
  letI : F.Faithful := ⟨by
    intro X Y a b same
    apply Hom.ext
    ext i j
    exact f.injective (congrArg (fun m : F.obj X ⟶ F.obj Y => m.matrix i j) same)⟩
  letI : F.Full := ⟨by
    intro X Y a
    let A : Matrix (Fin Y.rank) (Fin X.rank) S := a.matrix
    let M : Matrix (Fin Y.rank) (Fin X.rank) R := A.map f.symm.toRingHom
    have Yh : Y.e.map f.toRingHom*A=A := a.target
    have Xh : A*X.e.map f.toRingHom=A := a.source
    have tgt : Y.e*M = M := by
      have h := congrArg (fun B => B.map f.symm.toRingHom) Yh
      change (Y.e.map f.toRingHom * A).map f.symm.toRingHom = M at h
      rw [Matrix.map_mul] at h
      simpa [M,Matrix.map_map,Function.comp_def] using h
    have src : M*X.e = M := by
      have h := congrArg (fun B => B.map f.symm.toRingHom) Xh
      change (A * X.e.map f.toRingHom).map f.symm.toRingHom = M at h
      rw [Matrix.map_mul] at h
      simpa [M,Matrix.map_map,Function.comp_def] using h
    refine ⟨⟨M,(fun i j => hb _ _ (a.homogeneous i j)),tgt,src⟩,?_⟩
    apply Hom.ext
    ext i j
    exact f.apply_symm_apply _⟩
  letI : F.EssSurj := ⟨by
    intro Y
    exact ⟨mapObj f.symm.toRingHom hb Y,⟨eqToIso (recover f.symm hb hf Y)⟩⟩⟩
  letI : F.IsEquivalence := {}
  exact F.asEquivalence


/-- A genuine direct-sum grading has coefficient projections and finite
support for every element. The degreewise inverse of an integral isomorphism
is forced by these projections, rather than assumed. -/
structure Direct (G : Grading R) where
  proj : ℤ → R →+ R
  piece (d : ℤ) (x : R) : proj d x∈G.part d
  component (k d : ℤ) (x : R) (hx : x∈G.part d) : proj k x = if k=d then x else 0
  total (x : R) : ∃ s : Finset ℤ, ∑i∈s,proj i x=x

theorem inverse_preserves {G : Grading R} {H : Grading S} (f : R ≃+* S)
    (hf : preserves G H f) (A : Direct G) (B : Direct H) : preserves H G f.symm := by
  intro d y hy
  let x := f.symm y
  obtain ⟨s,eqn⟩ := A.total x
  have h (i : ℤ) : B.proj d (f (A.proj i x))=if d=i then f (A.proj i x) else 0 :=
    B.component _ _ _ (hf _ _ (A.piece _ _))
  have eval : f (∑i∈s,if d=i then A.proj i x else 0)=y := by
    calc
      _ = ∑i∈s,B.proj d (f (A.proj i x)) := by simp [h,apply_ite f]
      _ = B.proj d (f x) := by rw [←map_sum,←map_sum,eqn]
      _ = y := by rw [show f x=y from f.apply_symm_apply y,B.component _ _ _ hy,if_pos rfl]
  change f.symm y∈G.part d
  rw [←show (∑i∈s,if d=i then A.proj i x else 0)=f.symm y from f.injective (eval.trans (f.apply_symm_apply _).symm)]
  apply AddSubgroup.sum_mem
  intro i _
  by_cases h : d=i
  · simpa [h] using A.piece i x
  · simpa [h] using (G.part d).zero_mem

inductive GradedExpression {α : Type} (z : α → R) (degree : α → ℤ) : ℤ → R → Prop
  | scalar (a : ℤ) : GradedExpression z degree 0 (a:R)
  | generator (a : α) : GradedExpression z degree (degree a) (z a)
  | add (d x y) : GradedExpression z degree d x → GradedExpression z degree d y → GradedExpression z degree d (x+y)
  | mul (d e x y) : GradedExpression z degree d x → GradedExpression z degree e y → GradedExpression z degree (d+e) (x*y)
  | zero (d) : GradedExpression z degree d 0

theorem generated_preserves {α : Type} (z : α → R) (degree : α → ℤ) (G : Grading R) (H : Grading S)
    (generates : ∀d x,x∈G.part d → GradedExpression z degree d x)
    (f : R →+* S) (dots : ∀a,f (z a)∈H.part (degree a)) : preserves G H f := by
  intro d x hx
  have expression := generates d x hx
  clear hx
  induction expression with
  | scalar a =>
    simpa using (H.part 0).zsmul_mem H.one a
  | generator a => exact dots a
  | add d x y _ _ ix iy => simpa using (H.part d).add_mem ix iy
  | mul d e x y _ _ ix iy => simpa using H.mul d e _ _ ix iy
  | zero d => simpa using (H.part d).zero_mem

open CyclotomicFoams FoamWordComparison

def crossingDegree {m n : ℕ} : Gen m n → ℤ
  | .idem _ => 0
  | .dot _ _ => 2
  | .cross w s => if w s.left=w s.right then -2 else if adjacent (w s.left) (w s.right) then 1 else 0

/-- Compatibility with scalar change on all words and homogeneous idempotents.
It is also valid for a genuinely new idempotent over the new coefficient ring:
the second isomorphism is applied to every such matrix. -/
theorem base_change {R' S' : Type} [Ring R'] [Ring S'] (a : R →+* R') (b : S →+* S')
    (f : R ≃+* S) (k : R' ≃+* S') (square : ∀ x,k (a x)=b (f x)) {l m : ℕ}
    (M : Matrix (Fin l) (Fin m) R) :
    (M.map a).map k = (M.map f).map b := by ext i j; exact square _

theorem new_idempotent {P : Type} [Ring P] (f : R ≃+* P) {n : ℕ}
    (e : Matrix (Fin n) (Fin n) P) (he : e*e=e) :
    (e.map f.symm.toRingHom) * (e.map f.symm.toRingHom)=e.map f.symm.toRingHom ∧
    (e.map f.symm.toRingHom).map f.toRingHom=e := by
  constructor
  · rw [←Matrix.map_mul,he]
  · ext i j; exact f.apply_symm_apply _

/-- Graded projective equivalence for a generated word algebra. This includes
the actual matrix multiplicities and grading shifts, not only the degree-zero
algebra or its Grothendieck group. -/
def generated_equivalence {α : Type} (z : α → R) (degree : α → ℤ) (G : Grading R) (H : Grading S)
    (A : Direct G) (B : Direct H) (f : R ≃+* S)
    (generates : ∀d x,x∈G.part d → GradedExpression z degree d x)
    (images : ∀a,f (z a)∈H.part (degree a)) : Projective G ≌ Projective H := by
  let hf := generated_preserves z degree G H generates f.toRingHom images
  exact equivalent f hf (inverse_preserves f hf A B)

end MuThree.Application.GradedWords
