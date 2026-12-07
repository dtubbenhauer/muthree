import MuThree.Pigments

/-! The pigment/primitivity argument in Lemma 3D.1. Objects at a stage are
already cut by their specified color idempotents; their identity is that
idempotent. Only the local zip/circle round trip is required at a single
stage. The theorem composes an arbitrary dependent sequence of such stages.
-/
namespace MuThree.FoamTrace
open MuThree.Pigments

structure ColoredCategory where
  Obj : Type
  Hom : Obj → Obj → Type
  ident (x : Obj) : Hom x x
  comp : Hom y z → Hom x y → Hom x z
  act : E → Hom x y → Hom x y
  assoc (h : Hom z t) (g : Hom y z) (f : Hom x y) :
    comp (comp h g) f = comp h (comp g f)
  right_id (f : Hom x y) : comp f (ident x) = f
  left_id (f : Hom x y) : comp (ident y) f = f
  act_one (f : Hom x y) : act Pigments.one f = f
  act_assoc (a b : E) (f : Hom x y) : act a (act b f) = act (times a b) f
  scale_left (a : E) (g : Hom y z) (f : Hom x y) : comp (act a g) f = act a (comp g f)
  scale_right (a : E) (g : Hom y z) (f : Hom x y) : comp g (act a f) = act a (comp g f)

inductive Reduction (C : ColoredCategory) : C.Obj → C.Obj → Type where
  | stop (x) : Reduction C x x
  | append (path : Reduction C x y) (step : Local) (negative : Bool)
      (down : C.Hom y z) (up : C.Hom z y)
      (localLaw : C.comp down up = C.act (signedValue negative (weight step)) (C.ident z)) : Reduction C x z

noncomputable def projection {C : ColoredCategory} {x y : C.Obj} (r : Reduction C x y) : C.Hom x y := by
  induction r with
  | stop => exact C.ident x
  | append _ _ _ down _ _ previous => exact C.comp down previous

noncomputable def inclusion {C : ColoredCategory} {x y : C.Obj} (r : Reduction C x y) : C.Hom y x := by
  induction r with
  | stop => exact C.ident x
  | append _ _ _ _ up _ previous => exact C.comp previous up

def steps {C : ColoredCategory} {x y : C.Obj} : Reduction C x y → List Local
  | .stop _ => []
  | .append path step _ _ _ _ => step::steps path

def coefficient {C : ColoredCategory} {x y : C.Obj} : Reduction C x y → E
  | .stop _ => one
  | .append path step negative _ _ _ => times (signedValue negative (weight step)) (coefficient path)

theorem unit_coefficient {C : ColoredCategory} {x y : C.Obj} (r : Reduction C x y) :
    unit (coefficient r) := by
  induction r with
  | stop => exact ⟨one, times_one one⟩
  | append _ step negative _ _ _ ih => exact unit_mul (unit_signedValue negative (unit_weight step)) ih

theorem round_trip {C : ColoredCategory} {x y : C.Obj} (r : Reduction C x y) :
    C.comp (projection r) (inclusion r) = C.act (coefficient r) (C.ident y) := by
  induction r with
  | stop => exact (C.right_id _).trans (C.act_one _).symm
  | append path s negative down up law ih =>
    change C.comp (C.comp down (projection path)) (C.comp (inclusion path) up) = C.act (times (signedValue negative (weight s)) (coefficient path)) _
    rw [C.assoc, ←C.assoc (projection path),ih,C.scale_left,C.left_id,C.scale_right,law,C.act_assoc]
    rw [times_comm]

/-- A specialized trace of the closing matching is linear in integral
multiples of the integral inclusion. Its value on the colored identity
is a unit (a product of colored circle evaluations). -/
theorem inclusion_primitive {C : ColoredCategory} {x y : C.Obj} (r : Reduction C x y)
    (trace : C.Hom y y → E) (traceScale : ∀ a f, trace (C.act a f)=times a (trace f))
    (matchUnit : unit (trace (C.ident y))) (index : Int)
    (integralFactor : ∃ v, trace (C.comp (projection r) (inclusion r)) = scale index v) :
    index.natAbs=1 := by
  obtain ⟨v,h⟩ := integralFactor
  have e := unit_mul (unit_coefficient r) matchUnit
  rw [round_trip,traceScale] at h
  exact factor_unit index v (h ▸ e)

/-- On a free rank-one abelian group, an integral map is a generator
precisely when its coordinate in any integral basis has absolute value one. -/
theorem generates_rank_one (a : Int) (h : a.natAbs=1) (x : Int) : ∃ z, z*a=x := by
  have h' : a=1 ∨ a= -1 := Int.natAbs_eq_natAbs_iff.mp (show a.natAbs = (1:Int).natAbs from h)
  rcases h' with rfl|rfl
  · exact ⟨x,Int.mul_one x⟩
  · exact ⟨-x,by grind⟩

end MuThree.FoamTrace
