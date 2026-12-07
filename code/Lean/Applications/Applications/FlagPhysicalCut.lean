import Applications.FlagPhysicalBoundary
import Applications.FlagPhysicalFlow
import Applications.FlagMatchingTable
import Applications.FlagIntervalSupport
import Applications.FlagOrbitConstruction
import Applications.FlagTableSize

/-! Fixed-cut comparison for a physical foam pair. Labels throughout the
cyclotomic weight space are the rectangular tableaux of the actual content.
No permutation, modular upper label, Schubert multiplicity, or prior survivor
at either chosen diagram is part of the input. -/
noncomputable section
namespace MuThree.Application.FlagPhysicalCut
open CategoryTheory Limits Idempotents FlagKwon FlagOriginal FlagPhysicalOrder FlagOrderMultiplicity
open FlagMultiplicity FlagTableSize FlagIntervalSupport FlagOrbitRoute
open MuThree.FlagLabels PermutationRank

abbrev Label (r : ℕ) (ν : List ℕ) := {T : Rectangle r 3 // Content T ν}
noncomputable local instance labelDec {r : ℕ} {ν : List ℕ} : DecidableEq (Label r ν) := Classical.decEq _

/-- The characteristic-zero foam category at a signed cut. The two
input webs represent the matching and the actual foam web in the web basis.
The labels of all nonelliptic webs belong to one fixed crystal weight space. -/
structure Generic {n : ℕ} (B : Pair n) (r : ℕ) (ν : List ℕ) where
  slots : ν.length=2*r
  fibre : Medium B ℚ
  basis : Canonical fibre.C (Label r ν)
  R : basis.Web
  W : basis.Web
  matching : basis.object R≅(toKaroubi fibre.C).obj fibre.matching
  web : basis.object W≅(toKaroubi fibre.C).obj fibre.web

variable {n r : ℕ} {ν : List ℕ} {B : Pair n} (G : Generic B r ν)

def ordinaryFlow (hn : n≠0) := flow B G.fibre hn G.basis G.R G.W G.matching G.web
def V (hn : n≠0) := generic B G.fibre (ordinaryFlow G hn)

abbrev lower := (G.basis.label G.R).val
abbrev upper := (G.basis.label G.W).val
abbrev D := flagSize r ν

/- Kwon's unstandardized type-A multisegments for every crystal label
at the given weight. The size of the sink is computed from the content. -/
variable (native : ∀t : Label r ν,Native t.val)

def fixed : Fixed r (D (r:=r) (ν:=ν)) where
  lowerTable:=lower G
  upperTable:=upper G
  content i:=((G.basis.label G.W).property i).trans ((G.basis.label G.R).property i).symm
  lower:=FlagOrbitConstruction.orbit (native (G.basis.label G.R)) (from_content _ _ _ G.slots (G.basis.label G.R).property)
  upper:=FlagOrbitConstruction.orbit (native (G.basis.label G.W)) (from_content _ _ _ G.slots (G.basis.label G.W).property)

/-- Ordinary Brauer character on the whole integral web basis, together
with reduction of its diagrams, scalar endomorphisms of the matching
and the unit isomorphism of the grading shift functor. -/
structure Mod {n r : ℕ} {ν : List ℕ} {B : Pair n} (G : Generic B r ν) (p : ℕ) [Fact p.Prime] where
  fibre : Medium B (ZMod p)
  brauer : Brauer (Label r ν) fibre.C
  evaluation : G.basis.Web → Karoubi fibre.C
  matching : evaluation G.R≅(toKaroubi fibre.C).obj fibre.matching
  web : evaluation G.W≅(toKaroubi fibre.C).obj fibre.web
  lattice (v : G.basis.Web) : brauer.char (evaluation v)=G.basis.ordinary.char (G.basis.object v)
  scalars : End ((toKaroubi fibre.C).obj fibre.matching) ≃+* ZMod p
  shiftZero : brauer.shifts 0 ≅ 𝟭 (Karoubi fibre.C)

def residue {p : ℕ} [Fact p.Prime] (hn : n≠0) (M : Mod G p) : Residue (V G hn) p := by
  have latticeR:=((M.brauer.invariant _ _ ⟨M.matching⟩).symm.trans (M.lattice G.R)).trans
    (G.basis.ordinary.invariant _ _ ⟨G.matching⟩)
  have latticeW:=((M.brauer.invariant _ _ ⟨M.web⟩).symm.trans (M.lattice G.W)).trans
    (G.basis.ordinary.invariant _ _ ⟨G.web⟩)
  exact modular B G.fibre (ordinaryFlow G hn) M.fibre M.brauer
    (residue_match B _ _ _ hn _ M.scalars M.shiftZero latticeR) latticeR latticeW

/-- One realization of the entire KLR weight, its open and flag categories
over a splitting modular system. Each geometric orbit is specified by its
ordinary interval representative; all five functors are shared by every
label. The Brauer laws are on all pairs of labelled projectives. -/
structure FieldGeometry (hn : n≠0) (p : ℕ) [Fact p.Prime]
    (H : James.Coordinates (flagSize r ν)) (IC : FlagICTorsion.IntegralGroups (flagSize r ν)) where
  modFibre : Mod G p
  J : Type
  [dec : DecidableEq J]
  dynkin : Label r ν → J
  injective : Function.Injective dynkin
  orbits : Orbits J (flagSize r ν)
  atlas : Atlas orbits
  ranks : FlagRanks orbits r
  frame (u : Label r ν) : Frame (native u) ranks (dynkin u)
  series : Reciprocity (lower G) (residue G hn modFibre) atlas.source.stage dynkin
  polynomial : Perm (flagSize r ν) → Perm (flagSize r ν) → Laurent
  stalk (x w : Perm (flagSize r ν)) (t : ℤ) : polynomial x w t=FlagTransfer.coeff atlas.full.stage.chars w x t
  evaluate (x w) : H.change p x w=weight (polynomial x w)
  support : FlagRoute.Support atlas.full.stage
  ICparity : FlagRoute.IntegralIC (p:=p) atlas.full.stage IC
attribute [instance] FieldGeometry.dec

variable {H : ∀d,James.Coordinates d} {IC : FlagICTorsion.IntegralGroups (flagSize r ν)}

def coordinates {hn p} [Fact p.Prime] (M : FieldGeometry G native hn p (H _) IC) :
    FlagRoute.Coordinates (flagSize r ν) p (H _) := ⟨M.atlas.full.stage,M.polynomial,M.stalk,M.evaluate⟩

def atPrime (S : Schensted) {hn p} [Fact p.Prime] (M : FieldGeometry G native hn p (H _) IC) :
    AtPrime (fixed G native) (V G hn) (coordinates G native M) := by
  let P:=fixed G native
  have pass (u : Label r ν) (T : Orbit u.val (flagSize r ν)) :
      FlagRoute.Survives M.atlas.route (M.dynkin u) T.w := by
    let F:=M.frame u
    have eq:=same_orbit S (geometricOrbit F) T
    exact eq ▸ M.atlas.survives (M.dynkin u) (F.openStratum (injective_arrows _ F.rep))
  exact ⟨residue G hn M.modFibre,M.J,M.dynkin,M.injective,M.atlas.route,M.series,
    pass (G.basis.label G.R) P.lower,pass (G.basis.label G.W) P.upper⟩

/-- Lemma 4D.2, including cuts that split an adjacent arc at the endpoint.
The two permutations are given by sorting the native interval copies of
the two ordinary canonical-flow tableaux. -/
theorem every_prime (S : Schensted) {hn p} [Fact p.Prime] (M : FieldGeometry G native hn p (H _) IC) :
    let P:=fixed G native
    LongestDecreasingBound (FlagLongest.word P.lower.w) 3 ∧ LongestDecreasingBound (FlagLongest.word P.upper.w) 3 ∧
    M.polynomial P.lower.w P.upper.w = if p∣n then one else 0 := by
  exact ⟨(avoiding S _).1,(avoiding S _).2,coefficient _ (atPrime G native S M) hn⟩

end MuThree.Application.FlagPhysicalCut
