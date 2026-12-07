import Applications.FlagPartialBranch
import Applications.FlagIntegralAssembly

/-! The p-adic cyclotomic quotient and the two-partial-flag functor
compare through precisely the same dual Dynkin projectives. The maps
need not come with a pre-normalized choice of either shifted lift. -/
noncomputable section
namespace MuThree.Application.FlagTwoBranches
open CategoryTheory Limits Opposite FlagRoute FlagTransfer FlagMultiplicity FlagIntegralGeometry
open FlagGeomBranches FlagNormalizedBranch FlagRelativeShift FlagRetained

variable {O K I J : Type} [CommRing O] [Field K] [DecidableEq I] [DecidableEq J] {D : ℕ}
  {full : Stage (PermutationRank.Perm D)} (T : Route I D full)
  [Preadditive T.dynkin.C] [Preadditive T.opened.stage.C] [Preadditive T.flags.stage.C]
  [Linear O T.flags.stage.C] [Linear K T.dynkin.K] [Linear K T.opened.stage.K] [Linear K T.flags.stage.K]
  [HasFiniteBiproducts T.dynkin.Kᵒᵖ] [T.restrict.generic.Linear K] [T.descend.generic.Linear K]
  [T.descend.integral.Full]
  {C G : Type} [Category.{0} C] [Preadditive C] [Linear O C]
  [Category.{0} G] [Preadditive G] [Linear K G] [HasFiniteBiproducts G]
  {x w : PermutationRank.Perm D} {a b : I} (S : Survives T a x) (V : Survives T b w)
  (s : O→+*K) (injective : Function.Injective s)
  (B : Characters J C G) (F : Action (FlagOpposite.characters T.dynkin.chars) B) [F.generic.Linear K]
  [F.integral.Full] (undo : Shifts (K:=K) F)
  {lo hi : J} (lowerId : F.label a=some lo) (upperId : F.label b=some hi)
  (diag : coeff T.dynkin.chars a a 0=1) (chosen : coeff T.dynkin.chars b a 0=1)
  (schur : ∀u : End ((FlagOpposite.characters T.dynkin.chars).IC a 0),∃c : K,u=c • 𝟙 _)
  (low : ∀d,coeff B lo lo d=one d) (high : ∀d,coeff B hi lo d=one d)

/-- The uniform ordinary Schur, scalar-change, mixed-boundary and H⁰
identifications on the flag side. The vanishing condition is the
parity stalk degree in the constant pariversity. -/
structure Partial (a : I) (v : T.flags.I) where
  scalar (Y : T.flags.stage.C) (r : O) : T.flags.stage.chars.generic.map (r • 𝟙 Y)=s r • 𝟙 _
  integral : HZero O (T.flags.stage.chars.parity v)
  generic : HZero K (T.flags.stage.chars.generic.obj (T.flags.stage.chars.parity v))
  point : Type
  [cat : Category.{0} point]
  [add : Preadditive point]
  openDegree : I→ℤ
  /-- Ordinary point-stalk cohomology H^q at a point of each stratum. -/
  cohomology : I→ℤ→T.dynkin.K⥤point
  openStalk : 𝟙 ((cohomology a (openDegree a)).obj (T.dynkin.chars.IC a 0))≠0
  vanishing (i j) (q : ℤ) (h : (q : ZMod 2)≠(openDegree j : ZMod 2)) :
    IsZero ((cohomology i q).obj (T.dynkin.chars.generic.obj (T.dynkin.chars.parity j)))
  openHom : Open T.restrict.integral T.dynkin.chars.parity (fun i=>(openDegree i : ZMod 2))
attribute [instance] Partial.cat Partial.add

include injective F undo lowerId upperId diag chosen schur low high in
theorem ideal (webScalar : ∀(Y : C) (r : O),B.generic.map (r • 𝟙 Y)=s r • 𝟙 _)
    (intWeb : HZero O (B.parity lo)) (genWeb : HZero K (B.generic.obj (B.parity lo)))
    (M : Partial T s a S.onFlags) :
    (pair (O:=O) T.flags.stage.chars S.onFlags V.onFlags).ideal=(pair (O:=O) B lo hi).ideal := by
  let A:=FlagOpposite.characters T.dynkin.chars
  have diagonal : coeff A a a 0=1 := by change coeff T.dynkin.chars a a (-0)=1; simpa using diag
  have secondary : coeff A b a 0=1 := by change coeff T.dynkin.chars b a (-0)=1; simpa using chosen
  let web:=FlagNormalizedBranch.branch s F undo a b lo hi lowerId upperId diagonal secondary schur low high
    webScalar intWeb genWeb ⟨F.integral.map_surjective,F.integral.map_surjective⟩
  let part:=FlagPartialBranch.fromOccurrence T S V s diagonal schur M.scalar M.integral M.generic
    (fun i=>(M.openDegree i : ZMod 2)) (fun i=>M.cohomology i (M.openDegree i)) M.openStalk
    (fun i j h=>M.vanishing i j _ h) M.openHom chosen
  exact (partial_flags s injective (source A a b diagonal schur) _ _ web part).symm

end MuThree.Application.FlagTwoBranches
