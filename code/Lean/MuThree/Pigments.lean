import Std

/-! Lemma 3D.1. The coefficient ring for the separating pigment evaluation
is ℤ[ζ]/(ζ²−ζ+1), with ordered basis (1,ζ). The local coefficients are the
signed circle and zip evaluations of Mackaay–Vaz, (9) and Lemma 2.3. -/
namespace MuThree.Pigments

abbrev E := Int × Int

def one : E := (1,0)
def times (x y : E) : E := (x.1*y.1-x.2*y.2, x.1*y.2+x.2*y.1+x.2*y.2)
def minus (x y : E) : E := (x.1-y.1,x.2-y.2)
def conj (x : E) : E := (x.1+x.2,-x.2)
def scale (n : Int) (x : E) : E := (n*x.1,n*x.2)
def unit (x : E) : Prop := ∃ y, times x y = one

theorem times_assoc (x y z : E) : times (times x y) z = times x (times y z) := by
  apply Prod.ext <;> simp [times] <;> grind
theorem times_comm (x y : E) : times x y = times y x := by
  apply Prod.ext <;> simp [times] <;> grind
theorem times_one (x : E) : times x one = x := by simp [one,times]

theorem unit_mul {a b : E} (hu : unit a) (hv : unit b) : unit (times a b) := by
  obtain ⟨u,hu⟩ := hu
  obtain ⟨v,hv⟩ := hv
  refine ⟨times v u,?_⟩
  rw [times_assoc,←times_assoc b,hv,times_comm one,times_one,hu]

inductive Root | zero | one | zeta deriving DecidableEq, Repr
def value : Root → E | .zero => (0,0) | .one => (1,0) | .zeta => (0,1)

def zip (x y : Root) : E := minus (value x) (value y)

theorem zip_inverse (x y : Root) (h : x ≠ y) : times (zip x y) (conj (zip x y)) = one := by
  cases x <;> cases y <;> first | contradiction | decide

/-- P'(x) is the product of the two differences from the other roots. -/
def derivative : Root → E
  | .zero => times (zip .zero .one) (zip .zero .zeta)
  | .one => times (zip .one .zero) (zip .one .zeta)
  | .zeta => times (zip .zeta .zero) (zip .zeta .one)

theorem circle_inverse (x : Root) : times (conj (derivative x)) (derivative x) = one := by
  cases x <;> decide

inductive Local
  | zip (x y : Root) (distinct : x ≠ y)
  | circle (x : Root)
  | sign

def weight : Local → E
  | .zip x y _ => zip x y
  | .circle x => conj (derivative x)
  | .sign => (-1,0)

theorem unit_weight (s : Local) : unit (weight s) := by
  cases s with
  | zip x y h => exact ⟨_,zip_inverse x y h⟩
  | circle x => exact ⟨_,circle_inverse x⟩
  | sign => exact ⟨(-1,0),by decide⟩

/-- The sign of a local foam evaluation depends on the orientation of
its seam. Both choices multiply the unsigned formula by an integral unit. -/
def signedValue (negative : Bool) (a : E) : E :=
  if negative then times (weight .sign) a else a

theorem unit_signedValue (negative : Bool) {a : E} (h : unit a) :
    unit (signedValue negative a) := by
  cases negative
  · exact h
  · exact unit_mul (unit_weight .sign) h

def evaluation (steps : List Local) := (steps.map weight).foldr times one

theorem unit_evaluation (steps : List Local) : unit (evaluation steps) := by
  induction steps with
  | nil => exact ⟨one,rfl⟩
  | cons s ss ih => exact unit_mul (unit_weight s) ih

/-- An integral factor of a unit-valued colored evaluation has absolute
value one. This uses the literal free integral coordinates of the ring. -/
theorem factor_unit (d : Int) (v : E) (h : unit (scale d v)) : d.natAbs = 1 := by
  obtain ⟨w,h⟩ := h
  have e := congrArg Prod.fst h
  change (d*v.1)*w.1-(d*v.2)*w.2=1 at e
  have dv : d ∣ 1 := ⟨v.1*w.1-v.2*w.2,by grind⟩
  exact Nat.eq_one_of_dvd_one (Int.natAbs_dvd_natAbs.mpr dv)

theorem primitive_from_colored_trace (steps : List Local) {d : Int}
    (h : ∃ v, evaluation steps = scale d v) : d.natAbs = 1 := by
  obtain ⟨v,h⟩ := h
  exact factor_unit d v (h ▸ unit_evaluation steps)

end MuThree.Pigments
