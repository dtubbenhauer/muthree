import MuThree.BinaryGeometryRobert

/-! Reflection and specialization of the *individual* integral elementary
foams. Compatibility on the composite reduction is proved by induction.
In particular, neither a unit index nor the trace of the finished integral
inclusion is taken as a hypothesis. The maps are indexed by arbitrary
stage and site types, independently of the binary family. -/
namespace MuThree.BinaryGeometry.IntegralStages
open MuThree.Pigments MuThree.FoamTrace MuThree.MixedHom MuThree.BinaryGeometry.FoamMovie

/-- At stage g the integral states are degree-zero foams to the original
web. Appending one reflected zipper/cap precomposes by its integral foam.
Specialization with idempotents is integral-linear, and dot migration
identifies this single composition with its colored local operation. -/
structure Stages {C : ColoredCategory} {S G} {lab : S→Local} {ok : G→S→Prop} {next}
    (laws : LocalLaws C S G lab ok next) (initial : G) where
  hom : G → Presentation
  start : State (hom initial)
  add (g : G) (s : S) : ok g s → State (hom g) → State (hom (next g s))
  pigment (g : G) : State (hom g) → C.Hom (laws.object g) (laws.object initial)
  cylinder : pigment initial start=C.ident (laws.object initial)
  natural (g : G) (s : S) (v : ok g s) (x : State (hom g)) :
    pigment (next g s) (add g s v x)=C.comp (pigment g x) (laws.up g s v)
  linear (g : G) (z : Int) (x : State (hom g)) : pigment g (MixedHom.scale (hom g) z x)=C.act (z,0) (pigment g x)

noncomputable def accumulate {C : ColoredCategory} {S G} {lab : S→Local} {ok : G→S→Prop} {next initial}
    {laws : LocalLaws C S G lab ok next} (M : Stages laws initial) {g h : G}
    (ss : List S) (path : Path ok next g ss h) (x : State (M.hom g)) : State (M.hom h) :=
  match ss with
  | [] => empty_path path ▸ x
  | s::ss => let info := split_path path
             accumulate M ss info.2 (M.add _ s info.1 x)

theorem compatible {C : ColoredCategory} {S G} {lab : S→Local} {ok : G→S→Prop} {next initial}
    {laws : LocalLaws C S G lab ok next} (M : Stages laws initial) {g h : G}
    (ss : List S) (path : Path ok next g ss h) (x : State (M.hom g))
    (r : Reduction C (laws.object initial) (laws.object g)) (matchStart : M.pigment g x=inclusion r) :
    M.pigment h (accumulate M ss path x)=inclusion (extend laws ss path r) := by
  induction ss generalizing g with
  | nil => have eq := empty_path path; cases eq; exact matchStart
  | cons s ss ih =>
    rw [accumulate,extend]
    apply ih
    rw [M.natural,matchStart]; rfl

theorem unit_index {C : ColoredCategory} {S G} {lab : S→Local} {ok : G→S→Prop} {next initial}
    {laws : LocalLaws C S G lab ok next} (M : Stages laws initial) {final : G}
    (ss : List S) (path : Path ok next initial ss final) (B : Basis (M.hom final) 1)
    (trace : C.Hom (laws.object final) (laws.object final) → E)
    (linear : ∀ a f, trace (C.act a f)=times a (trace f))
    (closeUnit : unit (trace (C.ident (laws.object final)))) :
    (Pairing.index _ B (accumulate M ss path M.start)).natAbs=1 := by
  let r := extend laws ss path (.stop _)
  let x := accumulate M ss path M.start
  have same : M.pigment final x=inclusion r := compatible M ss path M.start (.stop _) M.cylinder
  apply inclusion_primitive r trace linear closeUnit
  let base := Pairing.basisVector _ B
  refine ⟨trace (C.comp (projection r) (M.pigment final base)),?_⟩
  have factor := congrArg (M.pigment final) (Pairing.factor_basis _ B x)
  rw [M.linear,same] at factor
  rw [factor,C.scale_right,linear]
  change times (Pairing.index _ B x,0) _ = Pigments.scale _ _
  simp [times,Pigments.scale,x,base]

end MuThree.BinaryGeometry.IntegralStages
