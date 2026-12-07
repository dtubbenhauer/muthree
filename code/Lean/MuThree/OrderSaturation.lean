import MuThree.Flags
import MuThree.Order
import MuThree.FoamTrace

/-! Integral lattice argument of Lemma 3E.1. An integral suborder of two
copies of the integers contains all diagonals. Showing that (λ,0) is
primitive *inside* it determines the entire suborder, including its index. -/
namespace MuThree.Order

/-- The additive part of an integral suborder that contains its unit. -/
structure IntegralCoordinates (inside : Int × Int → Prop) : Prop where
  diagonal : ∀ a, inside (a,a)
  difference : ∀ {a b c d}, inside (a,b) → inside (c,d) → inside (a-c,b-d)
  scaled : ∀ (k : Int) {a b}, inside (a,b) → inside (k*a,k*b)

private theorem least_positive (P : Nat → Prop) (n : Nat) (h : P n) :
    ∃ k, P k ∧ ∀ j, P j → k≤j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ j, P j ∧ j<n
    · obtain ⟨j,hj,lt⟩ := smaller
      exact ih j lt hj
    · refine ⟨n,h,?_⟩
      intro j hj
      have no : ¬j<n := fun q => smaller ⟨j,hj,q⟩
      omega

/-- Euclidean division proves that the coordinate differences form hℤ.
No prior choice of h and no assumption about the index of the order enter. -/
theorem integral_order (inside : Int × Int → Prop) (A : IntegralCoordinates inside)
    (scalar : Int) (positive : 0<scalar) (z : inside (scalar,0))
    (primitive : ∀ a c : Int, inside (a,0) → c*a=scalar → c.natAbs=1) (x y : Int) :
    inside (x,y) ↔ ∃ a b, MuThree.Flags.orderCoordinates scalar a b=(x,y) := by
  have hu : 0<scalar.toNat ∧ inside ((scalar.toNat:Int),0) := ⟨by omega,by simpa [Int.toNat_of_nonneg (by omega : 0≤scalar)] using z⟩
  obtain ⟨k,⟨kpos,kin⟩,least⟩ := least_positive (fun n => 0<n ∧ inside ((n:Int),0)) _ hu
  have kp : 0<(k:Int) := by omega
  have divides (d : Int) (hd : inside (d,0)) : (k:Int) ∣ d := by
    apply Int.dvd_of_emod_eq_zero
    have hremain := A.difference hd (A.scaled (d/k) kin)
    have er : inside (d%k,0) := by simpa [Int.emod_def,Int.mul_comm] using hremain
    have hlt := Int.emod_lt_of_pos d kp
    have hge := Int.emod_nonneg d (by omega : (k:Int)≠0)
    apply Classical.byContradiction
    intro nonzero
    have le := least (d%k).toNat ⟨by omega,by simpa [Int.toNat_of_nonneg hge] using er⟩
    omega
  obtain ⟨c,hc⟩ := divides scalar z
  have unit := primitive k c kin (by simpa [Int.mul_comm] using hc.symm)
  have hcpos : 0<c := by
    apply Classical.byContradiction
    intro nonpos
    have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0≤(k:Int)) (by omega : c≤0)
    omega
  have one : c=1 := by
    have hc' := Int.eq_natAbs_of_nonneg (by omega : 0≤c)
    rw [unit] at hc'; exact hc'
  have eq : scalar=(k:Int) := by simpa [one] using hc
  constructor
  · intro e
    have h := A.difference e (A.diagonal y)
    apply (MuThree.Flags.order_image _ _ _).mpr
    rw [eq]; exact divides _ (by simpa using h)
  · rintro ⟨a,b,h⟩
    rw [←h]
    have he := A.difference (A.diagonal a) (A.scaled (-b) z)
    simpa [MuThree.Flags.orderCoordinates,Int.neg_mul,Int.mul_neg,Int.mul_comm] using he

/-- The rational-root part of the preceding paragraph. For an integral
rank-two regular action the eigenvalues satisfy a monic quadratic. Clearing
the denominator of a reduced fraction forces its positive denominator to be
one. This lemma uses the actual numerator, denominator and polynomial. -/
theorem quadratic_integral_root (p : Int) (q : Nat) (b c : Int)
    (coprime : Int.gcd (q:Int) p=1)
    (root : p*p+(q:Int)*(b*p+c*q)=0) : q=1 := by
  have hd : (q:Int) ∣ p*p := ⟨-(b*p+c*q),by rw [Int.mul_neg]; omega⟩
  have bound := Int.gcd_mul_right_dvd_mul_gcd (q:Int) p p
  rw [coprime,Int.gcd_eq_natAbs_left_iff_dvd.mpr hd] at bound
  simp at bound
  exact bound

open FoamTrace Pigments

/-- Sandwich the endomorphism z=ip between the same projection and inclusion
on a fixed compatible pigment summand, as in manuscript line 1054. -/
noncomputable def sandwich {C : ColoredCategory} {x y : C.Obj} (r : Reduction C x y) : C.Hom y y :=
  C.comp (projection r) (C.comp (C.comp (inclusion r) (projection r)) (inclusion r))

theorem colored_sandwich {C : ColoredCategory} {x y : C.Obj} (r : Reduction C x y) :
    sandwich r = C.act (times (coefficient r) (coefficient r)) (C.ident y) := by
  unfold sandwich
  rw [C.assoc,←C.assoc,round_trip,C.scale_left,C.left_id,C.act_assoc]

/-- The geometric data still needed at the chosen colored summand are the
actual reduction r, the closing trace, and its identification on z. Once
these are supplied, the unit calculation, primitivity and full order follow.
The integral functional need only be evaluated on the order's scalar axis. -/
theorem integral_order_of_colored_trace (inside : Int × Int → Prop) (A : IntegralCoordinates inside)
    (scalar : Int) (positive : 0<scalar) (z : inside (scalar,0))
    {C : ColoredCategory} {x y : C.Obj} (r : Reduction C x y)
    (close : C.Hom y y → E) (linear : ∀ u, close (C.act u (C.ident y)) = times u (close (C.ident y)))
    (closure : unit (close (C.ident y)))
    (axis : Int → E) (scales : ∀ a k, inside (a,0) → axis (k*a) = scale k (axis a))
    (identification : axis scalar = close (sandwich r)) (s t : Int) :
    inside (s,t) ↔ ∃ a b, MuThree.Flags.orderCoordinates scalar a b=(s,t) := by
  apply integral_order inside A scalar positive z _ s t
  intro a c ha eq
  apply factor_unit c (axis a)
  rw [←scales a c ha,eq,identification,colored_sandwich,linear]
  exact unit_mul (unit_mul (unit_coefficient r) (unit_coefficient r)) closure

end MuThree.Order
