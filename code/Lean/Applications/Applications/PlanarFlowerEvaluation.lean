import Applications.ColorGluing
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.Linear.Basic

/-! Multilinear planar composition on the deformed foam category.
The full cup and cap are the images of two tuples of actual local maps.
Their middle object has the flower slot replaced by the six arcs. -/
noncomputable section
namespace MuThree.Application.PlanarFlower
open CategoryTheory SmallWebs DeformedFlower ColorGluing
open scoped Polynomial

variable {K : Type} [Field K] {I : Type} [DecidableEq I]
variable {C D : Type} [Category.{0} C] [Preadditive C] [Linear K C]
  [Category.{0} D] [Preadditive D] [Linear K D]
variable {F : FoamInterpretation} {H : Composition K F}

/-- The universal elementary foams and the action of the six dot variables.
Only the ordinary elementary lifts and their composite appear here. -/
structure Local (F : FoamInterpretation) (H : Composition K F) (C : Type)
    [Category.{0} C] [Preadditive C] [Linear K C] where
  flower : C
  arcs : C
  inc : MixedHom.State (F.hom SmallWebs.flower).inclusion → (arcs ⟶ flower)
  proj : MixedHom.State (F.hom SmallWebs.flower).projection → (flower ⟶ arcs)
  arc : ArcEnds K →ₗ[K] End arcs
  identity : arc unitArc = 𝟙 arcs
  compose (p i) : inc i ≫ proj p = arc (H.stack p i)

/-- Extend a morphism by vertical identity cylinders in the other disks. -/
def single (v : I → C) (a : I) (f : End (v a)) : End v :=
  fun j => if h : a=j then h ▸ f else 𝟙 (v j)

/-- Functorial composition with any fixed planar exterior is linear in
one disk when the other slots carry identity morphisms. -/
structure Plug (K I C D : Type) [Field K] [DecidableEq I]
    [Category.{0} C] [Preadditive C] [Linear K C]
    [Category.{0} D] [Preadditive D] [Linear K D] where
  functor : (I → C) ⥤ D
  slot (v : I → C) (a : I) : End (v a) →ₗ[K] End (functor.obj v)
  map_slot (v a f) : slot v a f=functor.map (single v a f)

namespace Local
variable (Z : Local F H C)

def object : Bool → C
  | true => Z.flower
  | false => Z.arcs

def arrow : (s t : Bool) → Z.object s ⟶ Z.object t
  | true,true => 𝟙 _
  | false,false => 𝟙 _
  | true,false => Z.proj (F.p SmallWebs.flower)
  | false,true => Z.inc (F.i SmallWebs.flower)

def active (U : Finset I) (a : I) : Bool := decide (a ∈ U)
def config (U : Finset I) : I → C := fun j => Z.object (active U j)
def step (U V : Finset I) : Z.config U ⟶ Z.config V :=
  fun j => Z.arrow (active U j) (active V j)

private def matchingEnd (s : Bool) : ArcEnds K →ₗ[K] End (Z.object s) :=
  match s with
  | false => Z.arc
  | true => 0

def arcAt (U : Finset I) (a : I) : ArcEnds K →ₗ[K] End (Z.config (U.erase a) a) :=
  matchingEnd Z (active (U.erase a) a)

private theorem same (s : Bool) : Z.arrow s s = 𝟙 _ := by cases s <;> rfl

private theorem on_site (s t : Bool) (hs : s=false) (ht : t=true) :
    Z.arrow s t ≫ Z.arrow t s = matchingEnd Z s (H.stack (F.p SmallWebs.flower) (F.i SmallWebs.flower)) := by
  subst s; subst t; exact Z.compose _ _

private theorem off_site (s t : Bool) (h : s=t) : Z.arrow s t ≫ Z.arrow t s=𝟙 _ := by
  subst t; simp [same]

theorem step_composite (U : Finset I) (a : I) (mem : a∈U) :
    Z.step (U.erase a) U ≫ Z.step U (U.erase a) =
      single (Z.config (U.erase a)) a (Z.arcAt U a (H.stack (F.p SmallWebs.flower) (F.i SmallWebs.flower))) := by
  funext j
  by_cases eq : a=j
  · subst j
    simpa only [single,dif_pos rfl] using
      on_site Z (active (U.erase a) a) (active U a) (by simp [active]) (by simp [active,mem])
  · simp only [single,dif_neg eq]
    exact off_site Z _ _ (by simp [active,Finset.mem_erase,Ne.symm eq])

theorem arc_identity (U : Finset I) (a : I) :
    single (Z.config (U.erase a)) a (Z.arcAt U a unitArc) = 𝟙 _ := by
  have base (s : Bool) (h : s=false) : matchingEnd Z s unitArc=𝟙 _ := by subst s; exact Z.identity
  funext j
  by_cases eq : a=j
  · subst j
    simpa only [single,dif_pos rfl] using base (active (U.erase a) a) (by simp [active])
  · simp [single,eq]

private theorem interchange_slots (s t u v : Bool)
    (slots : (s=false ∧ t=true ∧ u=true ∧ v=false) ∨ (s=true ∧ t=true ∧ u=false ∧ v=false) ∨
      (s=t ∧ t=u ∧ u=v)) :
    Z.arrow s t ≫ Z.arrow t u ≫ Z.arrow u t = Z.arrow s v ≫ Z.arrow v s ≫ Z.arrow s t := by
  rcases slots with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> simp [arrow]

/-- The left cup and the right projector act in distinct planar slots. -/
theorem interchange (U : Finset I) (a b : I) (ha : a∈U) (hb : b∈U) (ne : a≠b) :
    Z.step (U.erase a) U ≫ Z.step U (U.erase b) ≫ Z.step (U.erase b) U =
      Z.step (U.erase a) ((U.erase a).erase b) ≫
        Z.step ((U.erase a).erase b) (U.erase a) ≫ Z.step (U.erase a) U := by
  funext j
  apply interchange_slots
  by_cases ea : j=a
  · subst j; exact Or.inl (by simp [active,Finset.mem_erase,ha,ne])
  · by_cases eb : j=b
    · subst j; exact Or.inr (Or.inl (by simp [active,Finset.mem_erase,hb,Ne.symm ne]))
    · exact Or.inr (Or.inr (by simp [active,Finset.mem_erase,ea,eb]))

private theorem commute_slots (s t u : Bool) (disjoint : s=t ∨ s=u) :
    Z.arrow s t ≫ Z.arrow t s ≫ Z.arrow s u ≫ Z.arrow u s =
      Z.arrow s u ≫ Z.arrow u s ≫ Z.arrow s t ≫ Z.arrow t s := by
  rcases disjoint with rfl|rfl <;> simp [same]

theorem distinct (U : Finset I) (a b : I) (ne : a≠b) :
    Z.step U (U.erase a) ≫ Z.step (U.erase a) U ≫ Z.step U (U.erase b) ≫ Z.step (U.erase b) U =
      Z.step U (U.erase b) ≫ Z.step (U.erase b) U ≫ Z.step U (U.erase a) ≫ Z.step (U.erase a) U := by
  funext j
  apply commute_slots
  by_cases eq : j=a
  · subst j; right; simp [active,Finset.mem_erase,ne]
  · left; simp [active,Finset.mem_erase,eq]

end Local


variable {Edges Pigment : Type}
variable (Z : Local F H C) (P : Plug K I C D) (T : Charts I (Edges → Pigment))

abbrev web (U : Finset I) := P.functor.obj (Z.config U)

/-- Split foam evaluation, in the matrix units of MPT 3.10–3.13.
A dot on an exterior facet is natural for every tuple of local
morphisms. Its eigenvalue is the root marking that edge, by (3.13). These laws concern whole coloring spaces, before selecting any
exterior, disk, projector or reduced pattern. -/
structure Evaluation where
  eval (U V : Finset I) : (web Z P U ⟶ web Z P V) →ₗ[K] T.FullMat V U K
  identity (U) : eval U U (𝟙 _) = 1
  comp {U V W} (f : web Z P U ⟶ web Z P V) (g : web Z P V ⟶ web Z P W) :
    eval U W (f ≫ g)=eval V W g * eval U V f
  root : Pigment ↪ K
  dot (e : Edges) : P.functor ⟶ P.functor
  eigenvalue (U e) : eval U U ((dot e).app (Z.config U)) =
    Matrix.diagonal (fun x => root (T.profile U x e))

variable {T}
variable (E : Evaluation Z P T)

private def liftStep (U V : Finset I) : web Z P U ⟶ web Z P V := P.functor.map (Z.step U V)

private def liftArc (U : Finset I) (a : I) : ArcEnds K →ₗ[K] End (web Z P (U.erase a)) :=
  (P.slot (Z.config (U.erase a)) a).comp (Z.arcAt U a)

private theorem lift_identity (U : Finset I) (a : I) :
    liftArc Z P U a unitArc=𝟙 _ := by
  change P.slot _ _ _ = _
  rw [P.map_slot,Z.arc_identity]
  exact P.functor.map_id _

private theorem lift_comp (U : Finset I) (a : I) (ha : a∈U) :
    liftStep Z P (U.erase a) U ≫ liftStep Z P U (U.erase a) =
    liftArc Z P U a (H.stack (F.p SmallWebs.flower) (F.i SmallWebs.flower)) := by
  change P.functor.map _ ≫ P.functor.map _ = P.slot _ _ _
  rw [←Functor.map_comp,Z.step_composite U a ha,P.map_slot]

private theorem step_vertical (U V : Finset I) :
    T.Vertical (E.eval U V (liftStep Z P U V)) := by
  intro x y different
  obtain ⟨e,ne⟩ := Function.ne_iff.mp different
  have slide := congrArg (E.eval U V) ((E.dot e).naturality (Z.step U V))
  rw [E.comp,E.comp,E.eigenvalue,E.eigenvalue] at slide
  have entry := congrArg (fun M : T.FullMat V U K => M x y) slide
  simp only [Matrix.diagonal_mul,Matrix.mul_diagonal] at entry
  have nz : E.root (T.profile V x e) - E.root (T.profile U y e) ≠ 0 :=
    sub_ne_zero.mpr (fun h => ne (E.root.injective h))
  apply (mul_eq_zero.mp (show (E.root (T.profile V x e) - E.root (T.profile U y e)) *
      (E.eval U V (liftStep Z P U V)) x y = 0 from ?_)).resolve_left nz
  rw [sub_mul,sub_eq_zero]
  simpa only [mul_comm] using entry

/-- Full rectangular matrices of the physical inclusion and projection.
All three gluing identities follow from the planar functor. -/
def fullMaps : ColorGluing.FullMaps T F H where
  cap U a := E.eval U _ (liftStep Z P U (U.erase a))
  cup U a := E.eval _ U (liftStep Z P (U.erase a) U)
  glue U a := (E.eval (U.erase a) (U.erase a)).comp (liftArc Z P U a)
  cylinder U a _ := (congrArg (E.eval _ _) (lift_identity Z P U a)).trans (E.identity _)
  stacking U a ha := by rw [←E.comp, lift_comp Z P U a ha]; rfl
  apart U a b ha hb ne := by
    simp only [←E.comp,liftStep,←Functor.map_comp,Category.assoc]
    exact congrArg (fun f => E.eval _ _ (P.functor.map f)) (Z.interchange U a b ha hb ne)
  cap_vertical U a _ := step_vertical Z P E _ _
  cup_vertical U a _ := step_vertical Z P E _ _

private def endEvaluation (U : Finset I) : End (web Z P U) →ₐ[K] T.FullMat U U K :=
  AlgHom.ofLinearMap (E.eval U U) (E.identity U) (fun f g => E.comp g f)

private def inserted (U : Finset I) (a : I) : ArcEnds K →ₗ[K] End (web Z P U) :=
  ((Linear.rightComp K _ (liftStep Z P (U.erase a) U)).comp
    (Linear.leftComp K _ (liftStep Z P U (U.erase a)))).comp (liftArc Z P U a)

private theorem inserted_apply (U : Finset I) (a : I) (x : ArcEnds K) :
    inserted Z P U a x = liftStep Z P U (U.erase a) ≫ liftArc Z P U a x ≫ liftStep Z P (U.erase a) U := by
  exact Category.assoc _ _ _

private theorem inserted_unit (U : Finset I) (a : I) :
    inserted Z P U a unitArc = liftStep Z P U (U.erase a) ≫ liftStep Z P (U.erase a) U := by
  rw [inserted_apply,lift_identity,Category.id_comp]

/-- The universal insertion is the literal cup–cap composite. Its full
matrix factors through the reduced web by functoriality on the two
rectangular Hom spaces. -/
def insertion (U : Finset I) : Insertion (fullMaps Z P E) U (End (web Z P U)) where
  eval := endEvaluation Z P E U
  sandwich a := inserted Z P U a
  stack a ha := by
    rw [End.mul_def,inserted_unit,inserted_apply,←lift_comp Z P U a ha]
    simp only [Category.assoc]
  apart a b _ _ ne := by
    change inserted Z P U a unitArc * _ = _ * _
    simp only [inserted_unit,End.mul_def,liftStep,←Functor.map_comp,Category.assoc]
    exact congrArg P.functor.map (Z.distinct U a b ne).symm
  factor a _ := (congrArg (E.eval U U) (inserted_unit Z P U a)).trans (E.comp _ _)

end MuThree.Application.PlanarFlower
