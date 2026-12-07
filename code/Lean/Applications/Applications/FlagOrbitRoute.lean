import Applications.FlagGeomTransport
import Applications.FlagOriginal
import Mathlib.Algebra.Category.Grp.Basic

/-! Uniform routing of all surviving quiver orbits through the open
representation variety, frame-bundle descent, left/right flag refinements
and fixing the first full flag. Each pullback selects the dense orbit
over the original support. Only the first step can annihilate a label. -/
noncomputable section
namespace MuThree.Application.FlagOrbitRoute
open CategoryTheory Limits FlagRoute FlagTransfer PermutationRank

variable {I J : Type} [DecidableEq I] [DecidableEq J]

/-- Category of normalized parity sheaves in one of the geometries. -/
structure Model (I : Type) [DecidableEq I] where
  stage : Stage I
  [add : Preadditive stage.C]
  [bin : HasBinaryBiproducts stage.C]
  normalized : Normalization stage
  localRing (i : I) (e : End (stage.chars.parity i)) : IsUnit e ∨ IsUnit (1-e)
attribute [instance] Model.add Model.bin

/-- The two adjacent Hom groups in the localization triangle. Exactness
is recorded elementwise, and the obstruction is a real abelian group. -/
structure Triangle {C D : Type} [Category.{0} C] [Category.{0} D] [Preadditive D]
    (F : C⥤D) (P Q : C) where
  obstruction : AddCommGrp.{0}
  next : (F.obj P ⟶ F.obj Q) →+ obstruction
  exact (u) : next u=0 ↔ ∃a : P⟶Q,F.map a=u

theorem Triangle.onto {C D : Type} [Category.{0} C] [Category.{0} D] [Preadditive D]
    {F : C⥤D} {P Q : C} (T : Triangle F P Q) (vanishes : Subsingleton T.obstruction) :
    Function.Surjective (F.map : (P⟶Q)→_) :=
  fun u=>(T.exact u).mp (vanishes.elim _ _)

/-- Functorial geometry for an explicitly given support map. Its input
consists of ordinary IC pullbacks, parity preservation and restrictions
to the indicated dense orbit, uniformly on all source labels. -/
structure Edge (A : Model I) (B : Model J) (name : I→Option J) where
  geometry : Geometry A.stage B.stage B.normalized
  labels : geometry.label=name
  rankOne (i j) (h : geometry.label i=some j) : 𝟙 (geometry.integral.obj (A.stage.chars.parity i))≠0

/-- The two distinct ways of proving the indecomposability of every
surviving image: the boundary Hom sequence or full flag-bundle formula.
The full functors include the equivalences coming from descent and fixing. -/
inductive Method {A : Model I} {B : Model J} {name : I→Option J} (E : Edge A B name)
  | full (additive : E.geometry.integral.Additive) (full : E.geometry.integral.Full)
  | openTriangle (additive : E.geometry.integral.Additive)
      (T : ∀i,Triangle E.geometry.integral (A.stage.chars.parity i) (A.stage.chars.parity i))
      (vanishing : ∀i,Subsingleton (T i).obstruction)
  | smooth (P : GradedPull E.geometry)

def functor {A : Model I} {B : Model J} {name : I→Option J} (E : Edge A B name) (M : Method E) :
    Transport A.stage.chars B.stage.chars := by
  cases M with
  | full add full =>
    letI:=add;letI:=full
    exact open_transport E.geometry E.rankOne A.localRing (fun _ _ _=>E.geometry.integral.map_surjective)
  | openTriangle add T vanish =>
    letI:=add
    exact open_transport E.geometry E.rankOne A.localRing (fun i _ _=>(T i).onto (vanish i))
  | smooth P => exact smooth_transport E.geometry P E.rankOne

theorem labels {A : Model I} {B : Model J} {name : I→Option J} (E : Edge A B name) (M : Method E) :
    (functor E M).label=name := by cases M <;> exact E.labels

/-- The open dense orbit in a smooth flag-bundle inverse image. The
forgetful map classifies all refined orbits and recovers their base. -/
structure Refinement (I J : Type) where
  forget : J→I
  dense : I→J
  section_ (i) : forget (dense i)=i
  closure : J→J→Prop
  denseOpen (j) : closure j (dense (forget j))

theorem Refinement.injective (R : Refinement I J) : Function.Injective R.dense :=
  Function.LeftInverse.injective R.section_

structure Orbits (I : Type) (D : ℕ) where
  visible : I→Prop
  flags : Type
  left : Type
  right : Type
  [flagsEq : DecidableEq flags]
  [leftEq : DecidableEq left]
  [rightEq : DecidableEq right]
  frames : {i // visible i} ≃ flags
  leftFlags : Refinement flags left
  rightFlags : Refinement left right
  firstFlag : right ≃ Perm D
attribute [instance] Orbits.flagsEq Orbits.leftEq Orbits.rightEq

def restriction {D : ℕ} (O : Orbits I D) (i : I) : Option {a // O.visible a} := by
  classical exact if h : O.visible i then some ⟨i,h⟩ else none

def permutation {D : ℕ} (O : Orbits I D) (a : {i // O.visible i}) : Perm D :=
  O.firstFlag (O.rightFlags.dense (O.leftFlags.dense (O.frames a)))

structure Atlas {D : ℕ} (O : Orbits I D) where
  source : Model I
  opened : Model {i // O.visible i}
  partialFlags : Model O.flags
  left : Model O.left
  right : Model O.right
  full : Model (Perm D)
  opening : Edge source opened (restriction O)
  openLaw : Method opening
  descent : Edge opened partialFlags (fun i=>some (O.frames i))
  framesLaw : Method descent
  lhs : Edge partialFlags left (fun i=>some (O.leftFlags.dense i))
  leftLaw : Method lhs
  rhs : Edge left right (fun i=>some (O.rightFlags.dense i))
  rightLaw : Method rhs
  fixFlag : Edge right full (fun i=>some (O.firstFlag i))
  fixLaw : Method fixFlag

def Atlas.route {D : ℕ} {O : Orbits I D} (A : Atlas O) : Route I D A.full.stage where
  dynkin:=A.source.stage
  opened:=⟨_,A.opened.stage⟩
  flags:=⟨_,A.partialFlags.stage⟩
  left:=⟨_,A.left.stage⟩
  right:=⟨_,A.right.stage⟩
  restrict:=functor _ A.openLaw
  descend:=functor _ A.framesLaw
  refineLeft:=functor _ A.leftLaw
  refineRight:=functor _ A.rightLaw
  fixFlag:=functor _ A.fixLaw

/-- Every one of the five label identities follows from the uniform orbit
maps. Applying this only needs that the original Dynkin support lies in
the injective-arrows open. -/
def Atlas.survives {D : ℕ} {O : Orbits I D} (A : Atlas O) (i : I) (live : O.visible i) :
    Survives A.route i (permutation O ⟨i,live⟩) := by
  classical
  let a : {i // O.visible i}:=⟨i,live⟩
  refine ⟨a,O.frames a,O.leftFlags.dense (O.frames a),O.rightFlags.dense (O.leftFlags.dense (O.frames a)),?_,?_,?_,?_,?_⟩
  · change (functor _ A.openLaw).label _=_
    rw [labels];simp [restriction,live,a]
  · exact congrFun (labels _ A.framesLaw) _
  · exact congrFun (labels _ A.leftLaw) _
  · exact congrFun (labels _ A.rightLaw) _
  · exact congrFun (labels _ A.fixLaw) _

end MuThree.Application.FlagOrbitRoute
