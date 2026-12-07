import Applications.IntegralWebProjectives
import Mathlib.CategoryTheory.Shift.Basic
import Mathlib.Tactic

/-! Full rectangular comparison in Lemma 4C.1, with the integral
diagram action and the signed non-elliptic web object as endpoints.
The monomial input is an identity in the ordinary spider at v=1;
the actual retractions are produced from integral direct-sum splittings. -/
noncomputable section
namespace MuThree.Application.SignedWebEquivalence
open CategoryTheory Limits Idempotents CyclotomicFoams FoamWordComparison
open GradedWords IntegralWebProjectives
open scoped TensorProduct

variable {D R T : Type} [Category.{0} D] [Preadditive D] [HasFiniteBiproducts D]
  [HasShift D ℤ] [Ring R] [Ring T]

/-- Ordinary integral lowering word, entry in the word sum, elementary
foam splitting, and the decategorified monomial statement of Tubbenhauer
Corollary 4.11, after clearing divided powers. -/
structure Monomial {B V : Type} [AddCommGroup V] (χ : Basis B ℤ V) (basisWeb : B → D) (Tweb : D) (b : B) where
  ordinary : D
  wordIn : ordinary ⟶ Tweb
  wordOut : Tweb ⟶ ordinary
  wordId : wordIn ≫ wordOut=𝟙 _
  N : ℕ
  labels : Fin N → B
  shifts : Fin N → ℤ
  incl (j) : (shiftFunctor D (shifts j)).obj (basisWeb (labels j)) ⟶ ordinary
  proj (j) : ordinary ⟶ (shiftFunctor D (shifts j)).obj (basisWeb (labels j))
  splittings (j) : incl j ≫ proj j=𝟙 _
  powers : List ℕ
  monomial : (∑j,χ (labels j))=(((powers.map Nat.factorial).prod:ℕ):ℤ) • χ b

omit [Preadditive D] [HasFiniteBiproducts D] in
/-- The ordinary elementary splitting and spider-basis independence, with
all grading shifts handled by the shift functors themselves. -/
theorem basic_retract {B V : Type} [AddCommGroup V] (χ : Basis B ℤ V) (basisWeb : B → D)
    (Tweb : D) (b : B) (M : Monomial χ basisWeb Tweb b) (d : ℤ) :
    ∃k : ℤ, ∃u : (shiftFunctor D d).obj (basisWeb b) ⟶ (shiftFunctor D k).obj Tweb,
      ∃v : (shiftFunctor D k).obj Tweb ⟶ (shiftFunctor D d).obj (basisWeb b),u ≫ v=𝟙 _ := by
  obtain ⟨_,s,i,p,sec⟩ := WordGeneration.word_summand χ b M.ordinary
    (fun d b=>(shiftFunctor D d).obj (basisWeb b)) M.labels M.shifts M.incl M.proj M.splittings M.powers M.monomial
  let F := shiftFunctor D (d-s)
  let S := (shiftFunctorAdd' D s (d-s) d (by abel)).app (basisWeb b)
  refine ⟨d-s,S.hom ≫ F.map (i ≫ M.wordIn), F.map (M.wordOut ≫ p) ≫ S.inv,?_⟩
  have h : (i ≫ M.wordIn) ≫ M.wordOut ≫ p=𝟙 _ := by
    rw [Category.assoc,←Category.assoc M.wordIn,M.wordId,Category.id_comp,sec]
  simp only [Category.assoc,←F.map_comp_assoc,h,F.map_id,Category.id_comp,Iso.hom_inv_id]

/-- The signed additive web category is the additive closure of shifted
non-elliptic web objects. This finite integral presentation only records
the object decomposition; the word retractions are derived separately. -/
structure Webs (H : Grading R) (target : ShiftedEnd D H) where
  B : Type
  V : Type
  [group : AddCommGroup V]
  basis : Basis B ℤ V
  web : B → D
  word : D
  shiftWord (q : ℤ) : (shiftFunctor D q).obj word ≅ target.shift q
  ordinary (b : B) : Monomial basis web word b
  additive (X : D) : ∃N : ℕ, ∃b : Fin N→B, ∃q : Fin N→ℤ,
    Nonempty (X ≅ ⨁fun j=>(shiftFunctor D (q j)).obj (web (b j)))

attribute [instance] Webs.group

private theorem all_retracts {H : Grading R} (target : ShiftedEnd D H) (W : Webs H target) (X : D) :
    ∃N : ℕ,∃k : Fin N→ℤ,∃u : X ⟶ ⨁fun j=>target.shift (k j),
    ∃v : (⨁fun j=>target.shift (k j)) ⟶ X,u ≫ v=𝟙 X := by
  obtain ⟨N,b,q,⟨h⟩⟩ := W.additive X
  choose k u v sec using fun j=>basic_retract W.basis W.web W.word (b j) (W.ordinary (b j)) (q j)
  let inc := fun j=>u j ≫ (W.shiftWord (k j)).hom
  let pr := fun j=>(W.shiftWord (k j)).inv ≫ v j
  refine ⟨N,k,h.hom ≫ biproduct.map inc,biproduct.map pr ≫ h.inv,?_⟩
  have inside : biproduct.map inc ≫ biproduct.map pr=𝟙 _ := by
    apply biproduct.hom_ext
    intro j
    have hsec : inc j ≫ pr j=𝟙 _ := by simp [inc,pr,sec]
    simp only [Category.assoc,biproduct.map_π,biproduct.map_π_assoc,Category.id_comp]
    rw [hsec,Category.comp_id]
  simp [Category.assoc,←Category.assoc (biproduct.map inc),inside]

/-- Morita comparison over a single coefficient ring from the actual
word algebra equivalence and the monomial splittings of the signed webs. -/
def wordCategory {G : Grading R} {H : Grading T} (e : R ≃+* T)
    (h : preserves G H e) (back : preserves H G e.symm) (target : ShiftedEnd D H)
    (W : Webs H target) : Karoubi (Mat_ (ShiftWord G)) ≌ Karoubi D := by
  let F:=move e h back ⋙ shifted target
  apply WordKaroubi.equivalent (Mat_.lift F)
  intro X
  obtain ⟨N,k,u,v,sec⟩:=all_retracts target W X
  exact ⟨⟨Fin N,fun j=>⟨k j⟩⟩,u,v,sec⟩

variable {m n : ℕ} (r : ℕ) (β : Fin m → ℕ)
abbrev KLRWord := Source m n (toSink r) β (coefficient r)

/-- Integral LQR generator values and their fully faithful field realizations.
The fibre data have precisely the homogeneous Hom actions of Rouquier's
general universal highest-weight functor, as described in FoamWordComparison. -/
structure DiagramData (R T : Type) [Ring R] [Ring T] where
  extend : R →+* T
  faithful : Function.Injective extend
  generators : Gen m n→R
  relations : KLR (fun _=>false) β (extend ∘ generators)
  facets : Facets (rectangle r) generators
  generic : Fibre (edge:=toSink r) (β:=β) (highest:=coefficient r)
    (reorient (fun _=>false) (toSink r) generators)
  scalar : (ℚ ⊗[ℤ] (KLRWord (n:=n) r β)) ≃+ End generic.word
  genericOn (x) : scalar (1 ⊗ₜ[ℤ] x)=generic.fromKLR x
  residues (p : ℕ) (h : p.Prime) : ScalarFibre (edge:=toSink r) (β:=β) (highest:=coefficient r)
    (reorient (fun _=>false) (toSink r) generators) p

variable (A : DiagramData (n:=n) r β R T)
    [Module.Finite ℤ R] [Module.Flat ℤ (KLRWord (n:=n) r β)]
def onWords : KLRWord (n:=n) r β ≃+* R :=
  rectangle_word_iso r β A.extend A.faithful A.generators A.relations A.facets A.generic A.scalar A.genericOn A.residues

theorem on_generator (g : Gen m n) :
    onWords r β A (diagram g)=reorient (fun _=>false) (toSink r) A.generators g := by
  change rectangular_action r β A.extend A.faithful A.generators A.relations A.facets (diagram g)=_
  simp [rectangular_action,diagram]

/-- The map producing the equivalence is specifically the signed integral
diagram map. The target includes arbitrary integral signed-web projectives.
All its word summands come from the preceding integral foam computations. -/
def signed_equivalence (G : Grading (KLRWord (n:=n) r β)) (H : Grading R) (gDir : Direct G) (hDir : Direct H)
    (generation : ∀d z,z∈G.part d → GradedExpression (diagram (edge:=toSink r) (β:=β) (highest:=coefficient r)) crossingDegree d z)
    (degree : ∀g,A.generators g∈H.part (crossingDegree g))
    (target : ShiftedEnd D H) (W : Webs H target) : Karoubi (Mat_ (ShiftWord G)) ≌ Karoubi D := by
  let e := onWords r β A
  have fixed (g : Gen m n) : e (diagram g)∈H.part (crossingDegree g) := by
    rw [show e (diagram g)=_ from on_generator r β A g]
    cases g with
    | idem w => exact degree _
    | dot w j => exact degree _
    | cross w j =>
      simp only [reorient,signed]
      split <;> first | exact degree _ | exact (H.part _).neg_mem (degree _)
  let hf := generated_preserves _ _ G H generation e.toRingHom fixed
  let hb := inverse_preserves e hf gDir hDir
  let F := move e hf hb ⋙ shifted target
  apply WordKaroubi.equivalent (Mat_.lift F)
  intro X
  obtain ⟨N,k,u,v,sec⟩ := all_retracts target W X
  exact ⟨⟨Fin N,fun j=>⟨k j⟩⟩,u,v,sec⟩

include A in
/-- Extension of the integral word comparison to *any* commutative
coefficient ring, using the actual tensor-product algebra isomorphism. -/
def coefficients (k : Type) [CommRing k] :
    k ⊗[ℤ] KLRWord (n:=n) r β ≃ₐ[k] k ⊗[ℤ] R :=
  Algebra.TensorProduct.congr (AlgEquiv.refl (R:=k) (A₁:=k)) (AlgEquiv.ofRingEquiv (f:=onWords r β A) (fun x : ℤ=>map_intCast _ x))

theorem scalar_square (k : Type) [CommRing k] (x : KLRWord (n:=n) r β) :
    coefficients r β A k ((1:k) ⊗ₜ[ℤ] x)=(1:k) ⊗ₜ[ℤ] onWords r β A x := rfl

/-- A homogeneous word idempotent may appear for the very first time
after base change. The inverse word comparison carries its entire corner
projector back to the new cyclotomic algebra. -/
theorem split_after_base_change (k : Type) [CommRing k] {v : ℕ}
    (q : Matrix (Fin v) (Fin v) (k ⊗[ℤ] R)) (idem : q*q=q) :
    ∃ e : Matrix (Fin v) (Fin v) (k ⊗[ℤ] KLRWord (n:=n) r β),e*e=e ∧
      e.map (coefficients r β A k)=q := by
  let f := (coefficients r β A k).toRingEquiv
  refine ⟨q.map f.symm.toRingHom,?_,?_⟩
  · rw [←Matrix.map_mul,idem]
  · ext i j; exact f.apply_symm_apply _

end MuThree.Application.SignedWebEquivalence
