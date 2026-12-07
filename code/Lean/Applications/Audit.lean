import Applications
import Lean

#print axioms MuThree.Application.all_degrees
#print axioms MuThree.Application.cohomology_bounds
#print axioms MuThree.Application.integral_matrix_iso_of_fibers
#print axioms MuThree.Application.Disk.forked_shift

#print axioms MuThree.Application.real_second_bound
#print axioms MuThree.Application.Flower.residue_fields
#print axioms MuThree.Application.Flower.cokernel

#print axioms MuThree.Application.Orders.binary_foam_order
#print axioms MuThree.Application.Orders.quotient_order
#print axioms MuThree.Application.Orders.standard_basis
#print axioms MuThree.Application.DeformedFlower.all_odd_sectors
#print axioms MuThree.Application.Multiplicity.large_coefficient
#print axioms MuThree.Application.DeformedFlower.every_ordinary_sector
#print axioms MuThree.Application.DeformedFlower.ordinary_family
#print axioms MuThree.Application.Labels.rectangular_orbits
#print axioms MuThree.Application.DeformedFlower.universal_composite
#print axioms MuThree.Application.DeformedFlower.fixed_sector
#print axioms MuThree.Application.LocalForm.descend_primary
#print axioms MuThree.Application.Colors.partial_color_count
#print axioms MuThree.Application.Packing.sector_nonzero
#print axioms MuThree.Application.Primary.lift_torsion
#print axioms MuThree.Application.Primary.direct_factor
#print axioms MuThree.Application.LocalForm.padic_smith
#print axioms MuThree.Application.LocalForm.padic_cokernel
#print axioms MuThree.Application.Labels.same_labels
#print axioms MuThree.Application.Labels.all_arrows_injective

#print axioms MuThree.Application.Multiplicity.large_coefficient

#print axioms MuThree.Application.HoneycombVerified.honeycomb

/- In 1E.1 the target K only realizes degree-zero endomorphisms. The
Laurent coefficient is obtained from the reference category over k.
Keep the two fields and the two categories independently quantified. -/
section
open CategoryTheory MuThree.Application
open MuThree.Application.DeformedFlower MuThree.Application.HoneycombVerified
open MuThree.Application.HoneycombExpansion
open scoped TensorProduct
example {k K : Type} [Field k] [CharZero k] [Algebra Dyadic k]
    [Field K] [CharZero K] [Algebra Dyadic K] {L : ℕ} {forked : Bool}
    {M : Diagram k L forked} {A : Specialization M} (V : Integral A)
    {E C Label : Type} [Category.{0} E] [Preadditive E] [Linear K E]
    [Category.{0} C] [Preadditive C] [DecidableEq Label]
    (W : OrdinaryWeb K (K ⊗[Dyadic] V.D) E)
    (D : GradedWeb (k ⊗[Dyadic] V.D) Label C (vertices L forked) (boundary L forked))
    (large : 8192*(65+1)≤L) :
    (∀j, W.grade (W.endomorphism K (V.projectors K j)) 0) ∧
    ∃l t, 2^(L^2/512) ≤ D.coefficient l t := by
  have h := HoneycombVerified.honeycomb (k:=k) (A:=A) (E:=E) (C:=C) (Label:=Label) K V W D large
  exact ⟨h.2.1,h.2.2.2.2⟩
end

#print axioms MuThree.Application.WordGeneration.word_generation

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  for (name,info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless [`Applications,`Guralnick].any (fun p => p.isPrefixOf owner) do continue
    match info with
    | .axiomInfo _ => throwError "Local axiom in {owner}: {name}"
    | .thmInfo _ | .opaqueInfo _ | .defnInfo _ => roots := roots.push name
    | _ => pure ()
  let (_, deps) := ((roots.forM CollectAxioms.collect).run env).run {}
  let allowed := #[`propext,`Classical.choice,`Quot.sound,`Lean.ofReduceBool]
  for ax in deps.axioms do
    unless allowed.contains ax do throwError "Disallowed transitive axiom: {ax}"
  logInfo m!"Audited {roots.size} imported theorem, opaque and definition declarations, including generated auxiliaries. Axiom union {deps.axioms}."

/- The first version took the restricted cup–cap identity as a hypothesis.
For each repaired endpoint, inspect its proof and all project dependencies,
including the fields of any records it accepts. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let dependencies := fun (endpoint : Name) => Id.run do
    let mut todo := #[endpoint]
    let mut seen : NameSet := {}
    repeat
      let some name := todo.back? | break
      todo := todo.pop
      if seen.contains name then continue
      seen := seen.insert name
      let some index := env.getModuleIdxFor? name | continue
      unless (`Applications).isPrefixOf env.header.moduleNames[index.toNat]! do continue
      let some info := env.find? name | continue
      for dep in info.getUsedConstantsAsSet do
        unless seen.contains dep do todo := todo.push dep
    return seen
  let previous := `MuThree.Application.HoneycombExpansion.LocalEvaluation
  let required := #[`MuThree.Application.ReducedHoneycomb.fixed_iff,
    `MuThree.Application.ColorGluing.Charts.restrict_mul,
    `MuThree.Application.PlanarFlower.Local.step_composite]
  for endpoint in #[`MuThree.Application.HoneycombVerified.honeycomb,
      `MuThree.Application.HoneycombVerified.every_ordinary_sector,
      `MuThree.Application.HoneycombVerified.sharp,
      `MuThree.Application.HoneycombVerified.all_odd_sectors] do
    let seen := dependencies endpoint
    for name in seen do
      if previous.isPrefixOf name then
        throwError "{endpoint} depends on the old single-disk hypothesis {name}"
    for lemmaName in required do
      unless seen.contains lemmaName do throwError "{endpoint} does not use {lemmaName}"
    if endpoint != `MuThree.Application.HoneycombVerified.every_ordinary_sector then
      unless seen.contains `MuThree.Application.HoneycombVerified.Integral.inclusion_injective do
        throwError "{endpoint} omits the degree-zero inclusion into the ordinary special fiber"
  logInfo "Each of the four honeycomb endpoints uses the physical fiber, rectangular matrix restriction, and planar composition. None depends on LocalEvaluation."
  logInfo "All three endpoints using integral descent use the injective degree-zero inclusion."
  for endpoint in #[`MuThree.Application.FlagUniformLocal.form,
      `MuThree.Application.FlagUniformLocal.prime_power, `MuThree.Application.FlagUniformLocal.all_words] do
    let seen := dependencies endpoint
    for requiredName in #[`MuThree.Application.FlagOrderMultiplicity.generic_web,
        `MuThree.Application.FlagPrimitiveLift.Model.labelsOfUnshiftedCharacter] do
      unless seen.contains requiredName do throwError "{endpoint} does not use {requiredName}"
    if seen.contains `MuThree.Application.FlagEveryCut.MixedGroups then
      throwError "{endpoint} requires mixed-Hom vanishing as an extra hypothesis on the physical family"
  logInfo "All three physical flag-matrix endpoints derive the shift from the generic web character."
