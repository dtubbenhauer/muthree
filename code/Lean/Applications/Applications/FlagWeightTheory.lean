import Applications.FlagPhysicalCut
import Applications.FlagFrameCoordinates
import Applications.FlagBrauerEquivalence
import Applications.FlagArbitraryCut

/-! The literature interfaces for a full rectangular *weight*, independent
of any chosen web, pairing integer or chosen upper/lower tableau. The
cyclotomic projectives give the Brauer matrix; the signed web equivalence
pulls the character back to every signed projective. -/
noncomputable section
namespace MuThree.Application.FlagWeightTheory
open scoped TensorProduct
open CategoryTheory Idempotents Limits FlagKwon FlagRoute FlagOriginal FlagPhysicalCut
open FlagOrderMultiplicity FlagIntervalSupport FlagOrbitRoute FlagTableSize FlagMultiplicity
open PermutationRank MuThree.FlagLabels

noncomputable local instance labelDec {r : ℕ} {ν : List ℕ} : DecidableEq (Label r ν) := Classical.decEq _

structure SchubertTheory where
  H (D : ℕ) : James.Coordinates D
  KL (D p : ℕ) : Perm D → Perm D → Laurent
  IC (D : ℕ) : FlagICTorsion.IntegralGroups D

/-- Uniform Kato--Kwon orbit representative for a tableau, in the
usual interval normal form. The open partial flags take the actual
images of the successive arrow maps along the two arms. -/
structure Intervals {J : Type} [DecidableEq J] {r D : ℕ} {O : Orbits J D}
    {d : ℕ} {T : Rectangle r d} (N : Native T) (F : FlagRanks O r) (i : J) where
  K : Type
  [field : Field K]
  beta : ℕ→ℕ
  dimensionVector (j : Fin (2*r-1)) : beta (j.val+1)=3*min r (j.val+1)-((List.range' 1 (j.val+1)).map T.cols.flatten.count).sum
  rep : Labels.OrbitRep K r beta (datum N)
  frame : FlagFrameCoordinates.ImageFlags N rep F i
attribute [instance] Intervals.field

/-- The ordinary crystal embeds in the set of generic heads of the
cyclotomic quotient (Webster). The two sets of surviving ambient labels
are tested on the *same* cyclotomic ideal, independently in each field.
Their sizes come separately from the highest-weight space. -/
structure Heads (I J : Type) [DecidableEq J] where
  R : Type
  [ring : Ring R]
  [finite : Fintype J]
  [order : PartialOrder J]
  reduction : Labels.ModularComparison J R
  ideal : Set R
  dimension : ℕ
  ordinaryCount : (reduction.labels ideal true).card=dimension
  residueCount : (reduction.labels ideal false).card=dimension
  generic : I ≃ {i // i∈reduction.labels ideal true}

def Heads.modularSet {I J : Type} [DecidableEq J] (H : Heads I J) : Finset J := by
  letI:=H.finite
  letI:=H.order
  letI:=H.ring
  exact H.reduction.labels H.ideal false

def Heads.residue {I J : Type} [DecidableEq J] (H : Heads I J) :
    I ≃ {i // i∈H.modularSet} := by
  letI:=H.finite
  letI:=H.order
  letI:=H.ring
  have same:=Labels.invariant_labels H.reduction H.ideal H.dimension H.ordinaryCount H.residueCount
  exact H.generic.trans (Equiv.subtypeEquivRight (fun i=>by change i∈H.reduction.labels H.ideal true ↔ i∈H.reduction.labels H.ideal false; rw [same]))

@[simp] theorem Heads.name {I J : Type} [DecidableEq J] (H : Heads I J) (i : I) :
    (H.residue i).val=(H.generic i).val := rfl

def Heads.ordinary {I J : Type} [DecidableEq J] (H : Heads I J) : I ↪ J :=
  H.generic.toEmbedding.trans (Function.Embedding.subtype _)

abbrev Ambient {r : ℕ} (T : Rectangle r 3) :=
  FlagInflation.Dynkin (2*r-1) (strands T) (CyclotomicFoams.toSink r) (beta T)

/-- An integral lattice in the generic simple, with full generic
span and reduction literally its quotient by p. Inverting p suffices
over the complete DVR. The maps are equivariant for the common
integral Dynkin algebra. -/
structure StableReduction (p : ℕ) {R : Type} [Ring R] (generic residue : ModuleCat R) where
  lattice : ModuleCat R
  inclusion : lattice →ₗ[R] generic
  injective : Function.Injective inclusion
  spans (x : generic) : ∃t : ℕ,∃v,inclusion v=(p^t) • x
  modp : lattice →ₗ[R] residue
  onto : Function.Surjective modp
  kernel (v) : modp v=0 ↔ ∃z : lattice,v=p • z

def integralRestriction {r p : ℕ} (T : Rectangle r 3) {R : Type} [Ring R] (e : R ≃+* Ambient T)
    (M : FlagInflation.GrModule (ZMod p ⊗[ℤ] FoamWordComparison.Source (2*r-1)
      (strands T) (CyclotomicFoams.toSink r) (beta T) (CyclotomicFoams.coefficient r))) : ModuleCat R :=
  let i:=(Algebra.TensorProduct.includeRight : Ambient T →ₐ[ℤ] (ZMod p ⊗[ℤ] Ambient T)).toRingHom
  (ModuleCat.restrictScalars (i.comp e.toRingHom)).obj (FlagInflation.inflate (reducedQuotient T p) M).module

/-- Brauer's two projective/simple pairings, with the generic and modular
ambient heads separately indexed. They are identified below by 4C.2. -/
structure BrauerPairings {I J : Type} [DecidableEq I] [DecidableEq J] {r : ℕ} (p : ℕ)
    (T : Rectangle r 3) (M : Decomposition I) (F : FlagRoute.Stage J) (heads : Heads I J) where
  simple : I→FlagInflation.GrModule (ZMod p ⊗[ℤ] FoamWordComparison.Source (2*r-1)
    (strands T) (CyclotomicFoams.toSink r) (beta T) (CyclotomicFoams.coefficient r))
  reduction : I→FlagInflation.GrModule (ZMod p ⊗[ℤ] FoamWordComparison.Source (2*r-1)
    (strands T) (CyclotomicFoams.toSink r) (beta T) (CyclotomicFoams.coefficient r))
  integral : letI:=heads.ring; heads.R ≃+* Ambient T
  cyclotomic (a : heads.R) : a∈heads.ideal ↔ quotient T (integral a)=0
  modularSimple (j : I) : letI:=heads.ring; letI:=heads.finite; letI:=heads.order
    heads.reduction.modular (heads.residue j).val ≅ integralRestriction T integral (simple j)
  ordinaryLattice (i : I) : letI:=heads.ring; letI:=heads.finite; letI:=heads.order
    StableReduction p (heads.reduction.generic (heads.generic i).val) (integralRestriction T integral (reduction i))
  series (i) : FlagInflation.Series (reduction i) simple
  projective (j i) (s : FlagInflation.Series (reduction i) simple) (t : ℤ) :
    M.coeff j i t=FlagInflation.count s j t
  ambient (j i) (s : FlagInflation.Series (FlagInflation.inflate (reducedQuotient T p) (reduction i))
      (fun a=>FlagInflation.inflate (reducedQuotient T p) (simple a))) (t : ℤ) :
    FlagTransfer.coeff F.chars (heads.residue j).val (heads.generic i).val t=FlagInflation.count s j t

def BrauerPairings.common {I J : Type} [DecidableEq I] [DecidableEq J] {r p : ℕ}
    {T : Rectangle r 3} {M : Decomposition I} {F : FlagRoute.Stage J} {H : Heads I J}
    (B : BrauerPairings p T M F H) : GradedReciprocity p T M F H.ordinary :=
  ⟨B.simple,B.reduction,B.series,B.projective,fun j i s t=>by
    simpa only [Heads.name] using B.ambient j i s t⟩

/-- Category and coordinate conventions on a fixed signed weight space.
The projective Brauer pairing tests *all* pairs of simple modules and their
graded subquotients, before any of the physical graphs are chosen. -/
structure Weight (S : SchubertTheory) (r : ℕ) (ν : List ℕ) (p : ℕ) [Fact p.Prime]
    (native : ∀t : Label r ν,Native t.val) where
  A : Type
  [cat : Category.{0} A]
  [add : Preadditive A]
  [bip : HasFiniteBiproducts A]
  cyclotomic : Brauer (Label r ν) A
  zeroShift : cyclotomic.shifts 0≅𝟭 (Karoubi A)
  J : Type
  [dec : DecidableEq J]
  heads : Heads (Label r ν) J
  orbits : Orbits J (flagSize r ν)
  atlas : Atlas orbits
  ranks : FlagRanks orbits r
  intervals (u : Label r ν) : Intervals (native u) ranks (heads.ordinary u)
  pairings (u : Label r ν) : BrauerPairings p u.val cyclotomic.coefficients atlas.source.stage heads
  character (x w : Perm (flagSize r ν)) (t : ℤ) :
    S.KL _ p x w t=FlagTransfer.coeff atlas.full.stage.chars w x t
  specialize (x w : Perm (flagSize r ν)) : (S.H _).change p x w=weight (S.KL _ p x w)
  support : Support atlas.full.stage
  ordinaryIC : IntegralIC (p:=p) atlas.full.stage (S.IC _)
attribute [instance] Weight.cat Weight.add Weight.bip Weight.dec

variable {S : SchubertTheory} {r n p : ℕ} {ν : List ℕ} {B : FlagPhysicalOrder.Pair n}
    {N : ∀t : Label r ν,Native t.val} [Fact p.Prime]

def Weight.dynkin (T : Weight S r ν p N) := T.heads.ordinary
def Weight.reciprocity (T : Weight S r ν p N) (u : Label r ν) :=
  (T.pairings u).common

/-- Coefficient extension of physical web objects and the signed equivalence
on that weight. The same integral web represents the ordinary class of its
reduction. This definition contains neither a Schubert coefficient nor a
comparison of any web and Dynkin decomposition matrices. -/
structure Fibre (G : Generic B r ν) (T : Weight S r ν p N) where
  field : FlagPhysicalOrder.Medium B (ZMod p)
  equivalence : Karoubi field.C ≌ Karoubi T.A
  [forward : equivalence.functor.Additive]
  [backward : equivalence.inverse.Additive]
  evaluation : G.basis.Web→Karoubi field.C
  matching : evaluation G.R≅(toKaroubi field.C).obj field.matching
  web : evaluation G.W≅(toKaroubi field.C).obj field.web
  stable (v : G.basis.Web) :
    T.cyclotomic.char (equivalence.functor.obj (evaluation v))=G.basis.ordinary.char (G.basis.object v)
  scalar : End ((toKaroubi field.C).obj field.matching)≃+* ZMod p
attribute [instance] Fibre.forward Fibre.backward

def modular (G : Generic B r ν) (T : Weight S r ν p N) (F : Fibre G T) : Mod G p where
  fibre:=F.field
  brauer:=FlagBrauerEquivalence.pull F.equivalence T.cyclotomic
  evaluation:=F.evaluation
  matching:=F.matching
  web:=F.web
  lattice:=F.stable
  scalars:=F.scalar
  shiftZero:=FlagBrauerEquivalence.shiftZero F.equivalence T.cyclotomic T.zeroShift

def realization (G : Generic B r ν) (hn : n≠0) (T : Weight S r ν p N) (F : Fibre G T) :
    FieldGeometry G N hn p (S.H _) (S.IC _) where
  modFibre:=modular G T F
  J:=T.J
  dynkin:=T.dynkin
  injective:=T.dynkin.injective
  orbits:=T.orbits
  atlas:=T.atlas
  ranks:=T.ranks
  frame u:=FlagFrameCoordinates.frame (N u) (T.intervals u).rep (T.intervals u).frame
  series:=T.reciprocity (G.basis.label G.R)
  polynomial:=S.KL _ p
  stalk:=T.character
  evaluate:=T.specialize
  support:=T.support
  ICparity:=T.ordinaryIC

/-- A chart for Proposition 4D.1's arbitrary web, simultaneously on every
surviving tableau. The dense geometric orbit agrees with the explicitly
sorted interval permutation for each one, by Robinson--Schensted. -/
def orbitChart (RS : Schensted) (T : Weight S r ν p N) (length : ν.length=2*r) :
    FlagArbitraryCut.Orbits (Label r ν) T.J r (flagSize r ν) where
  flags:=T.orbits
  atlas:=T.atlas
  dynkin:=T.dynkin
  lives u:=(T.intervals u).frame.visible (injective_arrows _ (T.intervals u).rep)
  table:=Subtype.val
  native u:=FlagOrbitConstruction.orbit (N u) (from_content _ _ _ length u.property)
  classify u:=
    let F:=FlagFrameCoordinates.frame (N u) (T.intervals u).rep (T.intervals u).frame
    same_orbit RS (geometricOrbit F) (FlagOrbitConstruction.orbit _ _)

end MuThree.Application.FlagWeightTheory
