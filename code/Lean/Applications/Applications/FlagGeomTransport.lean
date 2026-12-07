import Applications.FlagRoute
import Applications.FlagIdealIso
import Applications.FlagRetained
import Mathlib.Tactic

/-! Construct the coefficient-transport functors in §4D. On an open
restriction the complementary odd Hom vanishes and gives surjectivity.
For a flag bundle, new degree-zero endomorphisms are allowed; their
positive-class tails are nilpotent. Normalization then follows from
uniqueness of the indecomposable parity extension of a rank-one system. -/
noncomputable section
namespace MuThree.Application.FlagRoute
open CategoryTheory Limits FlagTransfer FlagPullback OrderCategory

variable {I J : Type} [DecidableEq I] [DecidableEq J]

/-- Uniform parity-sheaf recognition on the target variety. The support
condition includes the normalized degree and the rank-one restriction
on the indicated open orbit. -/
structure Normalization (B : Stage J) [Preadditive B.C] [HasBinaryBiproducts B.C] where
  isParity : B.C → Prop
  onOrbit : B.C → J → Prop
  unique (P : B.C) (j : J) (p : isParity P) (openRank : onOrbit P j)
    (indecomp : Indecomposable P) : Nonempty (P ≅ B.chars.parity j)

variable (A : Stage I) (B : Stage J) [Preadditive B.C] [HasBinaryBiproducts B.C]

/-- The two geometric functors and base change, their effect on ordinary
intersection complexes, smooth/open preservation of parity, and their
rank-one restriction on each open orbit. No conclusion on the modular
indecomposable parity labels is assumed. -/
structure Geometry (N : Normalization B) where
  integral : A.C ⥤ B.C
  generic : A.K ⥤ B.K
  [additive : generic.Additive]
  square : integral ⋙ B.chars.generic ≅ A.chars.generic ⋙ generic
  label : I → Option J
  injective (i j : I) (b : J) : label i=some b → label j=some b → i=j
  parity (i j) (h : label i=some j) : N.isParity (integral.obj (A.chars.parity i))
  openRank (i j) (h : label i=some j) : N.onOrbit (integral.obj (A.chars.parity i)) j
  keepIC (i j) (h : label i=some j) (t : ℤ) : Nonempty (generic.obj (A.chars.IC i t) ≅ B.chars.IC j t)
  killIC (i) (h : label i=none) (t : ℤ) : IsZero (generic.obj (A.chars.IC i t))
attribute [instance] Geometry.additive

variable {A B} {N : Normalization B} (F : Geometry A B N)

def Geometry.toTransport (ind : ∀i j,F.label i=some j → Indecomposable (F.integral.obj (A.chars.parity i))) :
    Transport A.chars B.chars where
  integral:=F.integral
  generic:=F.generic
  square:=F.square
  label:=F.label
  injective:=F.injective
  keep i j h:=N.unique _ j (F.parity i j h) (F.openRank i j h) (ind i j h)
  keepIC:=F.keepIC
  killIC:=F.killIC

/-- Surjective degree-zero Hom on the open restriction (JMW
Corollary 2.8 and Proposition 2.11) applied to the same parity object.
A quotient of its local endomorphism ring has only trivial idempotents. -/
private def endDifference {V : Type} [Category.{0} V] [Preadditive V] {Z : V} (u v : End Z) : End Z := u-v

def open_transport [Preadditive A.C] [F.integral.Additive]
    (nonzero : ∀i j,F.label i=some j → 𝟙 (F.integral.obj (A.chars.parity i))≠0)
    (locality : ∀i (a : End (A.chars.parity i)),IsUnit a ∨ IsUnit (1-a))
    (onto : ∀i j,F.label i=some j → Function.Surjective (F.integral.map : End (A.chars.parity i)→_)) :
    Transport A.chars B.chars := by
  apply F.toTransport
  intro i j hi
  apply indecomposable_of_idempotents _ (nonzero i j hi)
  intro e idem
  obtain ⟨a,ha⟩:=onto i j hi e
  rcases locality i a with unit|unit
  · have he : IsUnit e := ha ▸ unit.map (F.integral.mapEnd _)
    exact Or.inr (he.mul_right_injective (by simpa only [mul_one] using idem : e*e=e*1))
  · have he : IsUnit (1-e) := by
      have u:=unit.map (F.integral.mapEnd (A.chars.parity i))
      have dif : (F.integral.mapEnd (A.chars.parity i)) (endDifference 1 a)=endDifference 1 e := by
        calc
          _ = endDifference (F.integral.map (𝟙 _)) (F.integral.map a) := F.integral.map_sub (f:=𝟙 _) (g:=a)
          _ = _ := by rw [F.integral.map_id,ha]; rfl
      change IsUnit (endDifference 1 e)
      rw [←dif]
      exact u
    have z : (1-e)*e=0 := by rw [sub_mul,one_mul,idem,sub_self]
    exact Or.inl (he.mul_right_injective (by simpa only [mul_zero] using z : (1-e)*e=(1-e)*0))

/-- A smooth refinement given on all graded maps. The faithful embedding
sends degree-zero target arrows to their actual homogeneous part. -/
structure GradedPull (F : Geometry A B N) where
  C : Type
  D : Type
  [c : Category.{0} C]
  [d : Category.{0} D]
  [ca : Preadditive C]
  [da : Preadditive D]
  src : Grades C
  dst : Grades D
  source : A.C ⥤ C
  target : B.C ⥤ D
  [faithful : target.Faithful]
  [targetAdd : target.Additive]
  pull : C ⥤ D
  [pullAdd : pull.Additive]
  flag : LerayHirsch src dst pull
  /-- Specified identification of the normalized underlying pullback. -/
  square (i : I) : FlagIdealRoute.IsoZero dst (target.obj (F.integral.obj (A.chars.parity i))) (pull.obj (source.obj (A.chars.parity i)))
  hom (T : B.C) (a : End T) : target.map a∈dst.part _ _ 0
  bound (i : I) : ∃ N : ℕ,∀d : ℤ,d≤-(N:ℤ) → ∀a : End (source.obj (A.chars.parity i)),a∈src.part _ _ d → a=0
  localRing (i : I) (a : End (source.obj (A.chars.parity i))) (h : a∈src.part _ _ 0) :
    ∃u : (End (source.obj (A.chars.parity i)))ˣ,((u⁻¹:(End (source.obj (A.chars.parity i)))ˣ):End (source.obj (A.chars.parity i)))∈src.part _ _ 0 ∧
    ((u:End _)=a ∨ (u:End _)=1-a)
attribute [instance] GradedPull.c GradedPull.d GradedPull.ca GradedPull.da GradedPull.faithful
  GradedPull.targetAdd GradedPull.pullAdd

def smooth_transport (G : GradedPull F)
    (nonzero : ∀i j,F.label i=some j → 𝟙 (F.integral.obj (A.chars.parity i))≠0) :
    Transport A.chars B.chars := by
  apply F.toTransport
  intro i j h
  apply indecomposable_of_idempotents _ (nonzero i j h)
  intro e idem
  let X:=A.chars.parity i
  have mapped := (G.square i).idempotents (idempotents G.src G.dst G.pull (G.source.obj X) G.flag (G.bound i) (G.localRing i))
    (G.target.map e) (G.hom _ e) (by
      change (G.target.mapEnd _ e)*(G.target.mapEnd _ e)=G.target.mapEnd _ e
      rw [←map_mul,idem])
  rcases mapped with z|u
  · exact Or.inl (G.target.map_injective (z.trans (G.target.map_zero _ _).symm))
  · exact Or.inr (G.target.map_injective (u.trans (G.target.map_id _).symm))

end MuThree.Application.FlagRoute
