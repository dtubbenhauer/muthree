import MuThree
import Lean

/- Re-state the printed theorem with its words written out independently.
If a block, order of the two coordinates, or parity changes this must be
rechecked.  The rank order and permutations here are the finite companion's. -/
section
open WebMu.Revised WebMu.Revised.Family WebMu.Revised.Family.Letter
open WebMu.Revised.Bar MuThree.Strip

example (R : BarReferences) (A₀ : AtomicCoordinates R)
    (W : WebCanonical.References R A₀.toCoordinateReferences) (K : KLReferences)
    (F : TensorKL R A₀ W K) (k : Nat) :
    let c := [A,A,B,A,B,B,A,A,C,A,C,C] ++ wordPower [B,B,B,A,A,C,A,C,C] k ++ [B,B,C,B,C,C]
    (ordinaryMu K (permutation (wordPower [A,B,C] (6+3*k))) (permutation c),
     ordinaryMu K (permutation (wordPower [A,B,C] (4+3*k) ++ [A,A,B,B,C,C])) (permutation c)) =
      if k%2=0 then (0,(2:Int)^(k/2)) else ((2:Int)^((k+1)/2),0) := by
  have eqn := ordinary_mu_pair R A₀ W K F k
  rw [Words.periodic_lower] at eqn
  exact eqn
end

#print axioms MuThree.Strip.ordinary_mu_pair
#print axioms MuThree.Strip.Variation.ordinary_mu_mass
#print axioms MuThree.Affine.Windows.spherical_to_ordinary
#print axioms MuThree.Affine.Windows.first_exponential_bound
#print axioms MuThree.FlagMasks.unique_mask4
#print axioms MuThree.FlagMasks.three_flower_integral
#print axioms MuThree.Double.leading_coefficient
#print axioms MuThree.Double.Diagram.fragment_leading_coefficient
#print axioms MuThree.Double.Diagram.bracket_derivation
#print axioms MuThree.Affine.Walks.second_exponential_bound
#print axioms MuThree.Affine.Weight.root_lattice

#print axioms MuThree.StripMass.Double.ordinary_chain_double
#print axioms MuThree.Ladder.maximum_attained
#print axioms MuThree.Honeycomb.quadratic_multiplicity
#print axioms MuThree.Honeycomb.fixed_exterior_nonzero
#print axioms MuThree.Flags.common_summand_ideals
#print axioms MuThree.BinaryGeometry.MixedClosure.mixed_prism_cut
#print axioms MuThree.BinaryGeometry.Census.binary_web_census_and_matching
#print axioms MuThree.Affine.Band.first_spherical_charges
#print axioms MuThree.Affine.PairedChoices.charge_product
#print axioms MuThree.Affine.Mean.charge_mean_order
#print axioms MuThree.Affine.Mean.third_exponential_bound
#print axioms MuThree.PrismRungs.binary_core_monic
#print axioms MuThree.PrismRungs.local_square
#print axioms MuThree.SmallWebs.ring_and_theta
#print axioms MuThree.BoundaryFoams.degree_zero_and_below
#print axioms MuThree.StripMass.SingleKL.sixty_six
#print axioms MuThree.OrdinaryPlanar.resolved_prime_bound

#print axioms MuThree.BinaryGeometry.IntegerPairings.integer_pairings
#print axioms MuThree.Honeycomb.Patches.fixed_exterior_bijection
#print axioms MuThree.Ladder.Axial.degree_count
#print axioms MuThree.RedGrading.paired_red_count
#print axioms MuThree.RedGrading.minimal_scalar_bound
#print axioms MuThree.Honeycomb.Patches.FlowerIso.retraction_ports

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  for (name,info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless [`MuThree,`WebMu,`WebReduction,`BinaryRail].any (fun p => p.isPrefixOf owner) do continue
    match info with
    | .axiomInfo _ => throwError "Local axiom in {owner}: {name}"
    | .thmInfo _ | .opaqueInfo _ | .defnInfo _ => roots := roots.push name
    | _ => pure ()
  let (_, deps) := ((roots.forM CollectAxioms.collect).run env).run {}
  let allowed := #[`propext,`Classical.choice,`Quot.sound,`Lean.ofReduceBool]
  for ax in deps.axioms do
    unless allowed.contains ax do throwError "Disallowed transitive axiom: {ax}"
  logInfo m!"Audited {roots.size} imported theorem, opaque and definition declarations, including generated auxiliaries. Axiom union {deps.axioms}."
