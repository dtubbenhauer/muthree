import Applications.FlagGeomBranches
import Applications.FlagRelativeShift

/-! A common unshifted Dynkin source for the web and partial flags in 4F.1.
An arbitrary branch may initially identify projective covers only up to
independent shifts. The generic unit entries determine their difference.
A single inverse shift then normalizes both objects and the retained top. -/
noncomputable section
namespace MuThree.Application.FlagNormalizedBranch
open CategoryTheory Limits FlagTransfer FlagMultiplicity FlagIntegralGeometry FlagGeomBranches FlagRetained
open FlagRelativeShift
variable {O K I J C G D L : Type} [CommRing O] [Field K] [DecidableEq I] [DecidableEq J]
  [Category.{0} C] [Category.{0} G] [Preadditive G] [Linear K G] [HasFiniteBiproducts G]
  [Category.{0} D] [Preadditive D] [Linear O D] [Category.{0} L] [Preadditive L]
  [HasFiniteBiproducts L] [Linear K L]
  {A : Characters I C G} {B : Characters J D L}

/-- Inverse shifts and scalar change, uniform on the entire two coefficient
systems. These natural isomorphisms belong to the grading and make no
assumption about any individual pair of normalized lifts. -/
structure Shifts (F : Action A B) where
  undo (t : ℤ) : D ⥤ D
  ungrade (t : ℤ) : L ⥤ L
  [undoFull (t : ℤ) : (undo t).Full]
  [ungradeLin (t : ℤ) : (ungrade t).Linear K]
  cancel (t : ℤ) : F.intShift t ⋙ undo t ≅ 𝟭 D
  genericCancel (t : ℤ) : F.genShift t ⋙ ungrade t ≅ 𝟭 L
  change (t : ℤ) : undo t ⋙ B.generic ≅ B.generic ⋙ ungrade t
  ordinary (i : J) (t : ℤ) : B.IC i t ≅ (F.genShift t).obj (B.IC i 0)
attribute [instance] Shifts.undoFull Shifts.ungradeLin

def pair (B : Characters J D L) (x w : J) : Objects O := ⟨D,B.parity x,B.parity w⟩

theorem regularIC (B : Characters J D L) (x : J) (t : ℤ) : 𝟙 (B.IC x t)≠0 := by
  intro zero
  have h:=B.zero _ ((IsZero.iff_id_eq_zero _).mpr zero) x t
  rw [B.basis] at h
  simp at h

variable (s : O→+*K) (F : Action A B) [F.generic.Linear K] (U : Shifts (K:=K) F)
  (a b : I) (x w : J) (lo : F.label a=some x) (hi : F.label b=some w)
  (diagonal : coeff A a a 0=1) (chosen : coeff A b a 0=1)
  (scalar : ∀u : End (A.IC a 0),∃r : K,u=r • 𝟙 _)
  (lower : ∀d,coeff B x x d=one d) (selected : ∀d,coeff B w x d=one d)

/-- The image of each integral projective is now the normalized object
itself, via genuine isomorphisms, and the same generic square commutes. -/
def square (scalars : ∀(Y : D) (r : O),B.generic.map (r • 𝟙 Y)=s r • 𝟙 _) :
    Square s (source A a b diagonal scalar) (pair (O:=O) B x w) := by
  let t:=F.integralDegree a
  let n:=F.integralDegree b
  have shift := common F lo hi diagonal chosen lower selected
  have same : n=t:=shift.2
  let integ:=F.integral ⋙ U.undo t
  let gen:=F.generic ⋙ U.ungrade t
  refine ⟨L,integ,B.generic,gen,?_,scalars,?_,?_⟩
  · exact Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (U.change t) ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight F.square _ ≪≫ Functor.associator _ _ _
  · exact (U.undo t).mapIso (F.modular a x lo) ≪≫ (U.cancel t).app _
  · have Fw : F.integral.obj (A.parity b) ≅ (F.intShift t).obj (B.parity w) := by
      simpa only [t,shift.2] using F.modular b w hi
    exact (U.undo t).mapIso Fw ≪≫ (U.cancel t).app _

/-- The same ordinary simple survives and the normalized branch is full
on both mixed Hom spaces. An independent nonvanishing assertion about
the common Dynkin summand is unnecessary. -/
def branch (scalars : ∀(Y : D) (r : O),B.generic.map (r • 𝟙 Y)=s r • 𝟙 _)
    (hIntegral : HZero O (B.parity x)) (hGeneric : HZero K (B.generic.obj (B.parity x)))
    (lift : Function.Surjective (F.integral.map : (A.parity a⟶A.parity b)→_) ∧
       Function.Surjective (F.integral.map : (A.parity b⟶A.parity a)→_)) :
    Branch s (source A a b diagonal scalar) (pair (O:=O) B x w) := by
  let S:=square s F U a b x w lo hi diagonal chosen scalar lower selected scalars
  let t:=F.integralDegree a
  have shift:=common F lo hi diagonal chosen lower selected
  have retained : F.generic.obj (A.IC a 0) ≅ B.IC x t := by
    simpa only [t,zero_add,shift.1] using F.rational a x lo 0
  let ordinary := (U.ungrade t).mapIso (retained ≪≫ U.ordinary x t) ≪≫ (U.genericCancel t).app (B.IC x 0)
  apply S.branch hIntegral hGeneric
  · change 𝟙 ((U.ungrade t).obj (F.generic.obj (A.IC a 0)))≠0
    intro zero
    have z:=congrArg (fun u : End _=>ordinary.inv≫u≫ordinary.hom) zero
    exact regularIC B x 0 (by simpa using z)
  · exact ⟨(U.undo t).map_surjective.comp lift.1,(U.undo t).map_surjective.comp lift.2⟩

end MuThree.Application.FlagNormalizedBranch
