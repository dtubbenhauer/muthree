import Applications.FlagInflation
import Applications.FlagGenericWeb
import Applications.FlagRoute
import Applications.LayeredMain
import MuThree.FlagLabelsAligned

/-! Fixed, prime-independent labels for the original chain or binary web at
any cut, and the aligned lower permutation. The modular complement and the
upper label are recovered from the integral order and ordinary own-flow
labels, before passing to the actual prime-dependent geometric categories. -/
noncomputable section
namespace MuThree.Application.FlagOriginal
open CategoryTheory Limits Idempotents FlagMultiplicity FlagRoute FlagOrderMultiplicity
open FlagKwon FlagLongest PermutationRank MuThree.FlagLabels
open WebMu.Revised.RSKBumping
open scoped TensorProduct

variable {I : Type} [DecidableEq I]

/-- The signed integral order of the web at the cut and its two ordinary
flow labels. The lower and upper are both chosen independently of p. -/
structure OrdinaryWeb (I : Type) [DecidableEq I] (n : ℕ) where
  A : Type
  [ring : Ring A]
  z : A
  saturated : Orders.Standard z
  square : z*z=(n:ℤ) • z
  C : Type
  [cat : Category.{0} C]
  [add : Preadditive C]
  [bip : HasFiniteBiproducts C]
  [lin : Linear ℚ C]
  W : C
  R : C
  matched : Matching (K:=ℚ) z n W R
  ordinary : Ordinary I C
  lower : I
  upper : I
  different : lower≠upper
  flowLower : 0<ordinary.char ((toKaroubi C).obj R) lower 0
  flowUpper : 0<ordinary.char ((toKaroubi C).obj W) upper 0
attribute [instance] OrdinaryWeb.ring OrdinaryWeb.cat OrdinaryWeb.add OrdinaryWeb.bip OrdinaryWeb.lin

/-- A residue realization of those same integral webs. The final two fields
are the definition of the Brauer character on these two *whole* integral
webs. No generic decomposition is supplied and no modular label of the
upper web is postulated. -/
structure Residue {n : ℕ} (V : OrdinaryWeb I n) (p : ℕ) [Fact p.Prime] where
  C : Type
  [cat : Category.{0} C]
  [add : Preadditive C]
  [bip : HasFiniteBiproducts C]
  [lin : Linear (ZMod p) C]
  W : C
  R : C
  matched : Matching (K:=ZMod p) V.z n W R
  brauer : Brauer I C
  lower : Nonempty ((toKaroubi C).obj R ≅ brauer.projective V.lower)
  latticeR : brauer.char ((toKaroubi C).obj R)=V.ordinary.char ((toKaroubi V.C).obj V.R)
  latticeW : brauer.char ((toKaroubi C).obj W)=V.ordinary.char ((toKaroubi V.C).obj V.W)
attribute [instance] Residue.cat Residue.add Residue.bip Residue.lin

theorem residue_indicator {n p : ℕ} [Fact p.Prime] (V : OrdinaryWeb I n) (M : Residue V p)
    (hn : n≠0) :
    M.brauer.coefficients.coeff V.upper V.lower=if p∣n then one else 0 :=
  indicator V.saturated n p hn V.square M.matched V.matched M.brauer V.ordinary V.lower V.upper
    V.different M.lower V.flowLower V.flowUpper M.latticeR M.latticeW

/-- The MPT canonical-flow tableaux of the boundary web and its adjacent-arc
matching, with the longest representatives of both actual two-flag orbits. -/
structure Fixed (r D : ℕ) where
  lowerTable : Rectangle r 3
  upperTable : Rectangle r 3
  content (i : Fin (2*r)) : upperTable.cols.flatten.count (i.val+1)=lowerTable.cols.flatten.count (i.val+1)
  lower : Orbit lowerTable D
  upper : Orbit upperTable D

variable {n p r D : ℕ} {V : OrdinaryWeb I n} {H : James.Coordinates D}
  {X : Fixed r D}

/-- The ordinary KLR weight is the prefix of the highest-minus-boundary
weights. Index i is the simple-root vertex i+1. -/
def beta (T : Rectangle r 3) (i : Fin (2*r-1)) : ℕ :=
  3*min r (i.val+1) - ((List.range' 1 (i.val+1)).map T.cols.flatten.count).sum

def strands (T : Rectangle r 3) := ∑i,beta T i

def quotient (T : Rectangle r 3) := FlagInflation.quotient (n:=strands T)
  (CyclotomicFoams.toSink r) (beta T) (CyclotomicFoams.coefficient r)

abbrev reducedQuotient (T : Rectangle r 3) (p : ℕ) :=
  (FlagInflation.scalarQuotient (quotient T) (ZMod p)).toRingHom

theorem reduced_surjective (T : Rectangle r 3) (p : ℕ) : Function.Surjective (reducedQuotient T p) :=
  FlagInflation.scalar_onto _ _ (FlagInflation.quotient_onto (n:=strands T) (CyclotomicFoams.toSink r) (beta T) (CyclotomicFoams.coefficient r))

/-- The residue of a stable lattice in every generic surviving simple.
The two general projective/simple Brauer pairings are evaluated on actual
graded composition series over the cyclotomic algebra and on its inflation
in the Dynkin algebra. The ambient Dynkin basis may contain other labels. -/
structure GradedReciprocity (p : ℕ) (T : Rectangle r 3) (M : Decomposition I)
    {J : Type} [DecidableEq J] (F : Stage J) (name : I→J) where
  simple : I→FlagInflation.GrModule (ZMod p ⊗[ℤ] FoamWordComparison.Source (2*r-1)
    (strands T) (CyclotomicFoams.toSink r) (beta T) (CyclotomicFoams.coefficient r))
  reduction : I→FlagInflation.GrModule (ZMod p ⊗[ℤ] FoamWordComparison.Source (2*r-1)
    (strands T) (CyclotomicFoams.toSink r) (beta T) (CyclotomicFoams.coefficient r))
  series (i : I) : FlagInflation.Series (reduction i) simple
  projective (j i : I) (T' : FlagInflation.Series (reduction i) simple) (t : ℤ) :
    M.coeff j i t=FlagInflation.count T' j t
  orbit (j i : I) (T' : FlagInflation.Series (FlagInflation.inflate (reducedQuotient T p) (reduction i))
      (fun a=>FlagInflation.inflate (reducedQuotient T p) (simple a))) (t : ℤ) :
    FlagTransfer.coeff F.chars (name j) (name i) t=FlagInflation.count T' j t

abbrev Reciprocity [Fact p.Prime] (T : Rectangle r 3) (W : Residue V p)
    {J : Type} [DecidableEq J] (F : Stage J) (name : I→J) :=
  GradedReciprocity p T W.brauer.coefficients F name

theorem GradedReciprocity.transfer {T : Rectangle r 3} {M : Decomposition I} {J : Type} [DecidableEq J]
    {F : Stage J} {name : I→J} (B : GradedReciprocity p T M F name) (j i : I) (t : ℤ) :
    M.coeff j i t=FlagTransfer.coeff F.chars (name j) (name i) t := by
  exact (B.projective j i (B.series i) t).trans
    ((FlagInflation.count_inflated (reducedQuotient T p) (reduced_surjective T p) (B.series i) j t).symm.trans
    (B.orbit j i (FlagInflation.inflateSeries _ (reduced_surjective T p) (B.series i)) t).symm)

theorem brauer_transfer [Fact p.Prime] {T : Rectangle r 3} {W : Residue V p} {J : Type} [DecidableEq J]
    {F : Stage J} {name : I→J} (B : Reciprocity T W F name) (j i : I) (t : ℤ) :
    W.brauer.coefficients.coeff j i t=FlagTransfer.coeff F.chars (name j) (name i) t :=
  B.transfer j i t

/-- The orbits of the two canonical-flow labels agree with the supports
of the two partially defined geometric transports, including open and
smooth-normalized pullbacks. The algebraic Brauer step is common to all
surviving labels; it is separated from these geometric functors. -/
structure AtPrime (X : Fixed r D) (V : OrdinaryWeb I n)
    (F : Coordinates D p H) [Fact p.Prime] where
  web : Residue V p
  J : Type
  [dec : DecidableEq J]
  dynkinLabel : I → J
  injective : Function.Injective dynkinLabel
  route : Route J D F.full
  lattice : Reciprocity X.lowerTable web route.dynkin dynkinLabel
  lower : Survives route (dynkinLabel V.lower) X.lower.w
  upper : Survives route (dynkinLabel V.upper) X.upper.w
attribute [instance] AtPrime.dec

theorem coefficient [Fact p.Prime] (F : Coordinates D p H) (P : AtPrime X V F)
    (hn : n≠0) : F.polynomial X.lower.w X.upper.w=if p∣n then one else 0 := by
  have same : F.polynomial X.lower.w X.upper.w=P.web.brauer.coefficients.coeff V.upper V.lower := by
    ext t
    exact (F.stalkCoefficient _ _ _).trans ((transfer P.route _ _ _ _ P.lower P.upper t).symm.trans
      (brauer_transfer P.lattice ..).symm)
  exact same.trans (residue_indicator V P.web hn)

theorem different [Fact p.Prime] {F : Coordinates D p H} (P : AtPrime X V F) : X.lower.w≠X.upper.w :=
  fun same=>V.different (P.injective (FlagRoute.injective P.lower P.upper same))

theorem avoiding (R : Schensted) (X : Fixed r D) :
    LongestDecreasingBound (word X.lower.w) 3 ∧ LongestDecreasingBound (word X.upper.w) 3 :=
  ⟨(arrays _ X.lower R).2,(arrays _ X.upper R).2⟩

/-- The physical cut between paired ends has the signed canonical-flow
tableau of consecutive tripods (MPT Definition 4.1, Lemma 4.3).
Only this unstandardized array and the number of flags enter. -/
theorem aligned_lower (R : Schensted) (X : Fixed r D) (bs : List Bool) (size : 2≤bs.length)
    (height : r=(normalize bs).length) (Dsize : D=dimension (normalize bs))
    (flow : X.lowerTable.cols=signedColumns r (signAt (normalize bs))) :
    X.lower.w=Layered.triples D := by
  apply R.inverse
  have native := (arrays _ X.lower R).1
  rw [flow] at native
  have aligned := aligned_normalized_lower bs size
  have dimen : D=3*bs.length/2 := Dsize.trans (normalized_dimension bs)
  have line : word (Layered.triples D)=reversedTriples D := by
    simpa [word,List.ofFn_eq_map] using Layered.oneLine_triples D
  exact native.trans ((show _=computation (reversedTriples D) by
    simpa only [height,dimen] using aligned.symm).trans (congrArg computation line.symm))

end MuThree.Application.FlagOriginal
