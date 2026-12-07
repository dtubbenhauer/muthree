import Applications.OrderPolynomial
import MuThree.BinaryGeometryIntegerPairings
import MuThree.OrderSaturation

/-! Color a physical reduction and its reflection. The chosen coloring of
every boundary leg is grey, so it has just one extension across the matching.
The two consecutive middle factors are the same colored round trip. -/
noncomputable section
namespace MuThree.Application.Orders
open FoamTrace Pigments MixedHom
open BinaryGeometry.Matching BinaryGeometry.Cells BinaryGeometry.FoamMovie BinaryGeometry.FoamSites BinaryGeometry.FoamColors
open BinaryGeometry.IntegerPairings BinaryGeometry.IntegralStages BinaryGeometry.Web
open BinaryRail PrismRungs

structure Reversal (C : ColoredCategory) where
  star {x y} : C.Hom x y → C.Hom y x
  id (x) : star (C.ident x)=C.ident x
  stack {x y z} (b : C.Hom y z) (a : C.Hom x y) : star (C.comp b a)=C.comp (star a) (star b)

theorem reflected_movie {C : ColoredCategory} {S G} {lab : S→Local} {ok : G→S→Prop} {next}
    (L : LocalLaws C S G lab ok next) (D : Reversal C)
    (localLaw : ∀g s h, D.star (L.up g s h)=L.down g s h)
    {x : C.Obj} {g h : G} (ss : List S) (path : Path ok next g ss h)
    (r : Reduction C x (L.object g)) (old : D.star (inclusion r)=projection r) :
    D.star (inclusion (extend L ss path r))=projection (extend L ss path r) := by
  induction ss generalizing g with
  | nil => have eqn := empty_path path; cases eqn; exact old
  | cons s rest ih =>
    rw [extend]
    apply ih
    simp only [inclusion,projection,D.stack,localLaw]
    congr 1

/-- The unique middle coloring after fixing the outer projector; each
reduced arc meets the boundary, whose pigment the seam movie computes. -/
theorem grey_singleton (w : List Move) :
    ∃! f : Leg (ofWord w) → Root, (∀l,f l=f (BinaryGeometry.Matching.matching l)) ∧
      ∀ l,f l=pigment (ofWord w) (.inserted l .pendant) := by
  refine ⟨fun _ => .zeta,⟨fun _ => rfl,fun _ => rfl⟩,?_⟩
  intro g h; funext l; exact h.2 l

/-- The integral degree-zero endomorphism multiplication and the general
matrix-block composition law when there is just one intervening compatible
coloring. Reflection is imposed only on elementary moves. -/
structure FoamProduct {S E w} (F : Interpretation S E w) (A : Type) [Ring A] where
  through : State F.maps.pair.inclusion → State F.maps.pair.projection → A
  stack i p j q : through i p*through j q=F.maps.pair.scalar p j • through i q
  view : A → F.C.Hom (F.colored.object []) (F.colored.object [])
  linear (a : ℤ) (x : A) : view (a • x)=F.C.act (a,0) (view x)
  reverse : Reversal F.C
  localStar (g s h) : reverse.star (F.colored.up g s h)=F.colored.down g s h
  project : State F.maps.pair.projection → F.C.Hom (F.colored.object []) (F.colored.object (Final w))
  reflection (i : State F.maps.pair.inclusion) : project (forward F.maps.reflect i) =
    reverse.star (F.integral.pigment (Final w) i)
  block (single : ∃! f : Leg (ofWord w) → Root, (∀l,f l=f (BinaryGeometry.Matching.matching l)) ∧
      ∀ l,f l=pigment (ofWord w) (.inserted l .pendant)) (i p) :
    view (through i p)=F.C.comp (F.integral.pigment (Final w) i) (project p)

variable {A : Type} [Ring A] {S E w} {F : Interpretation S E w}

def raw (T : FoamProduct F A) := T.through (inclusionOf w F.integral) (projectionOf F)

theorem raw_primitive (T : FoamProduct F A) : Primitive (raw T) := by
  let r := reduction w F.C F.colored
  let i := inclusionOf w F.integral
  let p := projectionOf F
  have incl : F.integral.pigment (Final w) i=inclusion r :=
    compatible F.integral _ (physical_path w) F.integral.start (.stop _) F.integral.cylinder
  have proj : T.project p=projection r := by
    rw [show p=forward F.maps.reflect i by rfl,T.reflection,incl]
    exact reflected_movie F.colored T.reverse T.localStar _ (physical_path w) (.stop _) (T.reverse.id _)
  have mid : T.view (raw T)=F.C.comp (inclusion r) (projection r) := by
    rw [raw,T.block (grey_singleton w),show inclusionOf w F.integral=i from rfl,show projectionOf F=p from rfl,incl,proj]
  let axis (a : A) := F.closed.trace (F.C.comp (projection r) (F.C.comp (T.view a) (inclusion r)))
  have unit : Pigments.unit (axis (raw T)) := by
    change Pigments.unit (F.closed.trace (F.C.comp (projection r) (F.C.comp (T.view (raw T)) (inclusion r))))
    rw [mid,←Order.sandwich,Order.colored_sandwich,F.closed.linear]
    exact unit_mul (unit_mul (unit_coefficient r) (unit_coefficient r)) (F.closed.unit_ident (gray_unit w))
  intro k u eq
  apply factor_unit k (axis u)
  rw [eq] at unit
  change Pigments.unit (F.closed.trace (F.C.comp (projection r) (F.C.comp (T.view (k • u)) (inclusion r)))) at unit
  rw [T.linear,F.C.scale_left,F.C.scale_right,F.closed.linear] at unit
  convert unit using 1
  unfold Pigments.scale times
  simp [axis]

theorem raw_sq (T : FoamProduct F A) : raw T*raw T=F.maps.pair.scalar (projectionOf F) (inclusionOf w F.integral) • raw T :=
  T.stack .. 

/-- Once the actual double gives rank two, no lattice-index or primitive
composite hypothesis remains. The sign is normalized as in §3E. -/
theorem binary_foam_order {S : Spider} {E : PlanarEvaluation S} (D : BinaryGeometry.DigonLaw.Rules E)
    (n : ℕ) (large : 4≤n) (F : Interpretation S E (BinaryRail.wordFor n))
    (T : FoamProduct F A) (basis : _root_.Basis (Fin 2) ℤ A) :
    ∃ z : A, (z=raw T ∨ z= -raw T) ∧ ∃ ϕ : A ≃+* AdjoinRoot (relation (n:ℤ)),ϕ z=AdjoinRoot.root _ := by
  have h := (binary_full D n large F).2.2.1
  let m := F.maps.pair.scalar (projectionOf F) (inclusionOf _ F.integral)
  change m.natAbs=n at h
  have hm : m=(n:ℤ) ∨ m= -(n:ℤ) := by omega
  have size : (2:ℤ)≤n := by omega
  rcases hm with pos|neg
  · refine ⟨raw T,Or.inl rfl,quotient_order basis _ _ size ?_ (raw_primitive T)⟩
    exact (raw_sq T).trans (congrArg (· • raw T) pos)
  · refine ⟨-raw T,Or.inr rfl,quotient_order basis _ _ size ?_ ?_⟩
    · rw [neg_mul_neg,raw_sq,show F.maps.pair.scalar _ _=m from rfl,neg,neg_smul,smul_neg]
    · intro k a eqn
      apply raw_primitive T k (-a)
      rw [smul_neg,←eqn,neg_neg]

end MuThree.Application.Orders
