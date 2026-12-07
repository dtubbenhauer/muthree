import Applications.FlagRefinedIdeals
import Applications.FlagTwoBranches

/-! The remaining integral flag functors on the actual orbit labels of
the route in §4D. The second Leray--Hirsch step inherits the negative
vanishing from the first. The closed/open Hom lifts at Y come from
the two parity obstructions applied in their actual directions. -/
noncomputable section
namespace MuThree.Application.FlagGeometricTail
open CategoryTheory Limits FlagTransfer FlagIntegralGeometry FlagRoute
open FlagGeomBranches FlagNormalizedBranch FlagRefinedIdeals FlagPullback FlagIdealRoute
variable {O : Type} [CommRing O]

/-- Total graded Hom and the inclusion of its degree-zero part for the
two specified normalized sheaves. -/
structure Total (P : Objects O) where
  C : Type
  [cat : Category.{0} C]
  [add : Preadditive C]
  [lin : Linear O C]
  G : Grades C
  zero : DegreeZero G P.lower P.upper (O:=O)
attribute [instance] Total.cat Total.add Total.lin

/-- The functor on total Homs extends the actual normalized degree-zero
pullback of the flag bundle. Its square consists of homogeneous degree-zero
isomorphisms on every object. -/
structure Bundle {P Q : Objects O} (U : Total P) (V : Total Q) (F : P.C⥤Q.C) where
  pull : U.C⥤V.C
  [add : pull.Additive]
  [lin : pull.Linear O]
  cohomology : FlagBundle U.G V.G pull
  normalized (X : P.C) : IsoZero V.G (V.zero.embed.obj (F.obj X)) (pull.obj (U.zero.embed.obj X))
  embedIso {X Y : Q.C} (e : X≅Y) : IsoZero V.G (V.zero.embed.obj X) (V.zero.embed.obj Y)
attribute [instance] Bundle.add Bundle.lin

def trans {D : Type} [Category.{0} D] [Preadditive D] {G : Grades D} {X Y Z : D}
    (e : IsoZero G X Y) (f : IsoZero G Y Z) : IsoZero G X Z where
  iso:=e.iso ≪≫ f.iso
  hom:=by simpa using G.comp_mem 0 0 _ _ e.hom f.hom
  inv:=by simpa using G.comp_mem 0 0 _ _ f.inv e.inv

def Bundle.edge {P Q : Objects O} {U : Total P} {V : Total Q} {F : P.C⥤Q.C}
    (L : Bundle U V F) (lower : F.obj P.lower ≅ Q.lower) (upper : F.obj P.upper ≅ Q.upper) :
    Edge U.G V.G L.pull P Q where
  src:=U.zero
  dst:=V.zero
  proof:=L.cohomology
  low:=trans (L.embedIso lower.symm) (L.normalized _)
  high:=trans (L.embedIso upper.symm) (L.normalized _)

variable {I : Type} [DecidableEq I] {D : ℕ} {full : Stage (PermutationRank.Perm D)}
  (T : Route I D full)
  [Preadditive T.flags.stage.C] [Preadditive T.left.stage.C] [Preadditive T.right.stage.C] [Preadditive full.C]
  [Linear O T.flags.stage.C] [Linear O T.left.stage.C] [Linear O T.right.stage.C] [Linear O full.C]
  [T.fixFlag.integral.Linear O] [T.fixFlag.integral.Full]
  {a b : I} {x w : PermutationRank.Perm D} (S : Survives T a x) (V : Survives T b w)

structure Refinements where
  both : Total (pair (O:=O) T.flags.stage.chars S.onFlags V.onFlags)
  left : Total (pair (O:=O) T.left.stage.chars S.onLeft V.onLeft)
  right : Total (pair (O:=O) T.right.stage.chars S.onRight V.onRight)
  first : Bundle both left T.refineLeft.integral
  second : Bundle left right T.refineRight.integral
  negative : Negative both.G (both.zero.embed.obj (T.flags.stage.chars.parity S.onFlags))
  rightH0 : HZero O (T.right.stage.chars.parity S.onRight)
  fixedH0 : HZero O (T.fixFlag.integral.obj (T.right.stage.chars.parity S.onRight))

/-- The full-flag ideal is exactly the integral ideal on the original
two flags. Fixing the first flag uses the full equivalence. -/
theorem full_ideal (M : Refinements (O:=O) T S V) :
    (pair (O:=O) full.chars x w).ideal=(pair (O:=O) T.flags.stage.chars S.onFlags V.onFlags).ideal := by
  let first:=M.first.edge (T.refineLeft.keep _ _ S.refineLeft).some (T.refineLeft.keep _ _ V.refineLeft).some
  let second:=M.second.edge (T.refineRight.keep _ _ S.refineRight).some (T.refineRight.keep _ _ V.refineRight).some
  let fix:=restriction (P:=pair (O:=O) T.right.stage.chars S.onRight V.onRight) (Q:=pair (O:=O) full.chars x w)
    T.fixFlag.integral (T.fixFlag.keep _ _ S.fixFlag).some (T.fixFlag.keep _ _ V.fixFlag).some
    M.rightH0 M.fixedH0 ⟨T.fixFlag.integral.map_surjective,T.fixFlag.integral.map_surjective⟩
  exact (restrict_preserves fix).trans ((refine_preserves (second.refinement (first.down M.negative))).trans
    (refine_preserves (first.refinement M.negative)))

/-- On the final open Y the lower sheaf is the pushforward of the closed
cell constant; the upper is the open restriction of the upper parity.
The ordinary cohomology of each orbit open system gives the test degree. -/
structure OpenUnion (Q : Objects O) where
  restrict : full.C⥤Q.C
  [linear : restrict.Linear O]
  lower : restrict.obj (full.chars.parity x) ≅ Q.lower
  upper : restrict.obj (full.chars.parity w) ≅ Q.upper
  h0 : HZero O (full.chars.parity x)
  hY : HZero O (restrict.obj (full.chars.parity x))
  point : Type
  [cat : Category.{0} point]
  [add : Preadditive point]
  testDegree : PermutationRank.Perm D→ℤ
  cohomology : PermutationRank.Perm D→ℤ→full.K⥤point
  openStalk : 𝟙 ((cohomology x (testDegree x)).obj (full.chars.IC x 0))≠0
  odd (i j) (q : ℤ) (diff : (q : ZMod 2)≠(testDegree j : ZMod 2)) :
    IsZero ((cohomology i q).obj (full.chars.generic.obj (full.chars.parity j)))
  boundary : Open restrict full.chars.parity (fun i=>(testDegree i : ZMod 2))
attribute [instance] OpenUnion.linear OpenUnion.cat OpenUnion.add

def OpenUnion.edge {Q : Objects O} (U : OpenUnion (full:=full) (x:=x) (w:=w) Q)
    (occurs : coeff full.chars w x 0=1) : Restrict (pair (O:=O) full.chars x w) Q := by
  letI : U.restrict.Linear O:=U.linear
  exact restriction (P:=pair (O:=O) full.chars x w) (Q:=Q) U.restrict U.lower U.upper U.h0 U.hY
    (U.boundary.mixed x w (same_parity full.chars (fun i=>(U.testDegree i : ZMod 2))
      (fun i=>U.cohomology i (U.testDegree i)) x w U.openStalk (fun i j h=>U.odd i j _ h) (by omega)))

end MuThree.Application.FlagGeometricTail
