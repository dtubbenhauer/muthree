import Applications.UniversalEnd
import Applications.OrderFibers

/-! The color of a degree-zero endomorphism is obtained by specializing
its common universal lift. The lift of a multiple is proved to be a
multiple in polynomial coordinates instead of postulating a pigment
specialization of an arbitrary ordinary endomorphism. -/
noncomputable section
namespace MuThree.Application.UniversalProduct
open BinaryGeometry.FoamMovie BinaryGeometry.IntegerPairings Lean MuThree.FoamTrace MuThree.Pigments
open UniversalFoam Orders MixedHom

/-- For an arbitrary integral foam endomorphism ring, turning the disk
identifies its degree-d group with the graded closed basis shifted by
the number of boundary legs. This is the usual closed freeness theorem,
with no claim about any numerical coefficient. -/
structure GradedEnd (A : Type) [Ring A] (rank : ℤ→ℕ) where
  group (d : ℤ) : Type
  groupLaw (d : ℤ) : AddCommGroup (group d)
  ordinary : @AddEquiv A (group 0) _ (groupLaw 0).toAdd
  basis (d : ℤ) : letI:=groupLaw d; _root_.Basis (Fin (rank d)) ℤ (group d)

variable {A : Type} [Ring A] {r : ℤ→ℕ}

def degreeBasis (Q : GradedEnd A r) : _root_.Basis (Fin (r 0)) ℤ A := by
  letI := Q.groupLaw 0
  exact (Q.basis 0).map Q.ordinary.symm.toIntLinearEquiv

theorem below_zero (Q : GradedEnd A r) (neg : ∀d<0,r d=0) (d : ℤ) (hd : d<0) : Subsingleton (Q.group d) := by
  letI := Q.groupLaw d
  let B := Q.basis d
  refine ⟨fun x y=>B.equivFun.injective (funext (fun i=>?_))⟩
  have hz:=neg d hd
  have := i.isLt; omega

variable {C : ColoredCategory} {S G} {lab : S→Local} {ok : G→S→Prop} {next initial delta}
  {L : LocalLaws C S G lab ok next} (M : Movie L initial delta) {f : G}
  {P : Presentation} {m : ℤ→ℕ} (T : Terminal M f m P) (H : ReflectedPair P)

/-- The universal composite of a foam diagram and its reflection.
Standard specialization at the origin, elementary reflection, and the
unique middle color-block multiplication are each imposed separately.
The block law is quantified over *every* universally drawn inclusion. -/
structure Product (Q : GradedEnd A r) (UniqueMiddle : Prop) where
  through : State P→State H.opposite→A
  stack (i p j q) : through i p*through j q=H.compose p j • through i q
  universal : M.Draw f→Vector r
  graded (x) : M.degree f x=0 → Homogeneous (universal x) 0
  origin (x) (h : M.degree f x=0) : constantAt (universal x)=
    (degreeBasis Q).equivFun (through (T.ordinary x) (forward H.reflect (T.ordinary x)))
  color : Vector r→C.Hom (L.object initial) (L.object initial)
  scalar (a : ℤ) (v) : color (a • v)=C.act (a,0) (color v)
  star : Reversal C
  singleStep (g s h) : star.star (L.up g s h)=L.down g s h
  block (x) : UniqueMiddle → color (universal x)=C.comp (M.color f x) (star.star (M.color f x))

variable {Q : GradedEnd A r} {UniqueMiddle : Prop} (F : Product M T H Q UniqueMiddle)

def composite (x : M.Draw f) := F.through (T.ordinary x) (forward H.reflect (T.ordinary x))

theorem primitive (nogap : ∀d<0,r d=0) (single : UniqueMiddle)
    (xs : List S) (path : Path ok next initial xs f) (degree : (xs.map delta).sum=0)
    (trace : C.Hom (L.object f) (L.object f)→E)
    (linear : ∀a v,trace (C.act a v)=times a (trace v)) (circle : unit (trace (C.ident _))) :
    Primitive (composite M T H F (UniversalFoam.stack M xs path M.start)) := by
  let x := UniversalFoam.stack M xs path M.start
  let R := extend L xs path (.stop _)
  have incl : M.color f x=inclusion R := color_stack M xs path M.start (.stop _) M.cylinder
  have gz : M.degree f x=0 := by rw [show M.degree f x=_ from grade_stack M xs path M.start,M.start_zero,degree,add_zero]
  have reflected : F.star.star (inclusion R)=projection R :=
    reflected_movie L F.star F.singleStep xs path (.stop _) (F.star.id _)
  have block : F.color (F.universal x)=C.comp (inclusion R) (projection R) := by rw [F.block x single,incl,reflected]
  let sandwich (v) := trace (C.comp (projection R) (C.comp (F.color v) (inclusion R)))
  have one : unit (sandwich (F.universal x)) := by
    unfold sandwich
    rw [block,←MuThree.Order.sandwich,MuThree.Order.colored_sandwich,linear]
    exact unit_mul (unit_mul (unit_coefficient R) (unit_coefficient R)) circle
  intro a y h
  have start : constantAt (F.universal x)=a • (degreeBasis Q).equivFun y := by
    rw [F.origin x gz]
    change (degreeBasis Q).equivFun (composite M T H F x)=_
    rw [show composite M T H F x=a • y from h,map_smul]
  have lifts:=lift_divisor nogap _ (F.graded x gz) a _ start
  have val (v : Vector r) : sandwich (a • v)=Pigments.scale a (sandwich v) := by
    unfold sandwich
    rw [F.scalar,C.scale_left,C.scale_right,linear]
    simp [Pigments.scale,times]
  rw [lifts,val] at one
  exact factor_unit a _ one

end MuThree.Application.UniversalProduct
