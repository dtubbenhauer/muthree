import Applications.FlagMain
import Applications.OrdinaryFoamOrder

/-! The saturated order and normalized matching maps in the Schubert
comparison are constructed from the very same flower, theta, or binary
foam movie. The case distinction precedes the prime. The integral generator
sign is chosen once, so both fibres use its same image. -/
noncomputable section
namespace MuThree.Application.FlagPhysicalOrder
open CategoryTheory Limits Idempotents
open MuThree.MixedHom MuThree.BinaryGeometry.IntegerPairings MuThree.BinaryGeometry.Robert
open FoamOrderClassification PhysicalFoamOrder RedPigmentMovie RedGenerators
open UniversalFoam UniversalProduct MuThree.SmallWebs.PigmentGeometry
open MuThree.BinaryGeometry MuThree.Double.Diagram BinaryRail PrismRungs
open FlagOrderMultiplicity FlagOriginal
open scoped TensorProduct

/-- The integral web and its actual two mixed generators. The final field
is an output of the physical order computations below. -/
structure Pair (n : ℕ) where
  A : Type
  [ring : Ring A]
  P : Presentation
  hom : ReflectedPair P
  through : State P → State hom.opposite → A
  inc : State P
  proj : State hom.opposite
  order : Integral n (hom.compose proj inc) (through inc proj)
attribute [instance] Pair.ring

structure SmallData {G : RedGrading.Graph} (W : SmallWebs.Web) (D : Drawing G) where
  A : Type
  [ring : Ring A]
  foam : Foams D (smallMixed W)
  endomorphisms : GradedEnd A (smallRanks W)
  product : Product foam.universal foam.terminal foam.pair endomorphisms (fixedMiddle D)
  terms : reducedTerm W (foam.pair.compose (RedGenerators.proj D foam) (RedGenerators.inc D foam))
attribute [instance] SmallData.ring

structure WordData (S : Spider) (E : PlanarEvaluation S) (K : RibbonEvaluation.Laws) (w : List Move) where
  A : Type
  [ring : Ring A]
  foam : UniversalBinary.Diagrams S E w
  endomorphisms : GradedEnd A (BinaryOrder.endRanks K w)
  product : BinaryOrder.Maps K w foam endomorphisms
  terms : TermLaw _ (allOrientations w).items (fits w) (foam.pair.compose (UniversalBinary.proj foam) (UniversalBinary.inc foam))
attribute [instance] WordData.ring

/-- Uniform local foam and spider interpretations, before a particular
integer or a field has been selected. -/
structure Realization where
  spider : Spider
  planar : PlanarEvaluation spider
  digon : DigonLaw.Rules planar
  bracket : RibbonEvaluation.Laws
  small₂ : SmallData SmallWebs.flower flowerDrawing
  small₃ : SmallData SmallWebs.theta thetaDrawing
  words (w : List Move) : WordData spider planar bracket w

def flowerPair (B : SmallData SmallWebs.flower flowerDrawing) : Pair 2 :=
  ⟨B.A,B.foam.P,B.foam.pair,B.product.through,RedGenerators.inc _ B.foam,RedGenerators.proj _ B.foam,
    (PhysicalFoamOrder.flower B.foam B.endomorphisms B.product B.terms).2.some⟩

def thetaPair (B : SmallData SmallWebs.theta thetaDrawing) : Pair 3 :=
  ⟨B.A,B.foam.P,B.foam.pair,B.product.through,RedGenerators.inc _ B.foam,RedGenerators.proj _ B.foam,
    (PhysicalFoamOrder.theta B.foam B.endomorphisms B.product B.terms).2.some⟩

def wordPair (F : Realization) (n : ℕ) (hn : 4≤n) : Pair n :=
  let B:=F.words (wordFor n)
  ⟨B.A,B.foam.P,B.foam.pair,B.product.through,UniversalBinary.inc B.foam,UniversalBinary.proj B.foam,
    (PhysicalFoamOrder.binary n hn F.digon B.foam B.endomorphisms B.product B.terms).2.some⟩

def physical (F : Realization) : (n : ℕ) → 2≤n → Pair n
  | 0, hn => by omega
  | 1, hn => by omega
  | 2, _ => flowerPair F.small₂
  | 3, _ => thetaPair F.small₃
  | k+4, _ => wordPair F (k+4) (by omega)

def ordinary {A : Type} [Ring A] {K : MuThree.OrdinaryMixed.Laws} {ms : List Bool}
    (F : Foams (MuThree.Ladder.Axial.Indexed.drawing ms) (OrdinaryFoamOrder.mixed K ms))
    {S : MuThree.StripSix.PlanarRules} (Q : GradedEnd A (OrdinaryFoamOrder.endRanks S ms))
    (T : Product F.universal F.terminal F.pair Q (fixedMiddle (MuThree.Ladder.Axial.Indexed.drawing ms)))
    (R : OrdinaryFoamOrder.terms (ms:=ms) (F.pair.compose (RedGenerators.proj _ F) (RedGenerators.inc _ F))) :
    Pair (MuThree.Ladder.Axial.Indexed.lambda ms) :=
  ⟨A,F.P,F.pair,T.through,RedGenerators.inc _ F,RedGenerators.proj _ F,(OrdinaryFoamOrder.order F Q T R).2.some⟩

variable {n : ℕ} (B : Pair n) {I : Type} [DecidableEq I]

/-- Category and coefficient extension of a chosen pair, with the two actual
composition equations for *any* pair of mixed morphisms. -/
structure Medium (K : Type) [Field K] where
  C : Type
  [cat : Category.{0} C]
  [add : Preadditive C]
  [bip : HasFiniteBiproducts C]
  [linear : Linear K C]
  web : C
  matching : C
  base : Fiber (K:=K) B.hom B.through web matching
attribute [instance] Medium.cat Medium.add Medium.bip Medium.linear

def normalized {K : Type} [Field K] (M : Medium B K) :
    Matching (K:=K) B.order.z n M.web M.matching := by
  apply Classical.choice
  rcases B.order.normalized with ⟨z,m⟩|⟨z,m⟩
  · exact ⟨⟨M.base.change,M.base.up B.inc,M.base.down B.proj,by rw [M.base.matching,m,Int.cast_natCast],
      by rw [M.base.web,z]⟩⟩
  · exact ⟨⟨M.base.change,M.base.up B.inc,-M.base.down B.proj,
      by rw [Preadditive.comp_neg,M.base.matching,m,Int.cast_neg,Int.cast_natCast,neg_smul,neg_neg],
      by rw [Preadditive.neg_comp,M.base.web,z,TensorProduct.tmul_neg,map_neg]⟩⟩

structure Flow (I : Type) [DecidableEq I] (M : Medium B ℚ) where
  character : Ordinary I M.C
  lower : I
  upper : I
  different : lower≠upper
  low : 0<character.char ((toKaroubi M.C).obj M.matching) lower 0
  high : 0<character.char ((toKaroubi M.C).obj M.web) upper 0

def generic (M : Medium B ℚ) (G : Flow B I M) : OrdinaryWeb I n where
  A:=B.A
  z:=B.order.z
  saturated:=B.order.standard
  square:=B.order.sq
  C:=M.C
  W:=M.web
  R:=M.matching
  matched:=normalized B M
  ordinary:=G.character
  lower:=G.lower
  upper:=G.upper
  different:=G.different
  flowLower:=G.low
  flowUpper:=G.high

def modular {p : ℕ} [Fact p.Prime] (M : Medium B ℚ) (G : Flow B I M) (P : Medium B (ZMod p))
    (brauer : Brauer I P.C)
    (lower : Nonempty ((toKaroubi P.C).obj P.matching ≅ brauer.projective G.lower))
    (baseR : brauer.char ((toKaroubi P.C).obj P.matching)=G.character.char ((toKaroubi M.C).obj M.matching))
    (baseW : brauer.char ((toKaroubi P.C).obj P.web)=G.character.char ((toKaroubi M.C).obj M.web)) :
    Residue (generic B M G) p where
  C:=P.C
  W:=P.web
  R:=P.matching
  matched:=normalized B P
  brauer:=brauer
  lower:=lower
  latticeR:=baseR
  latticeW:=baseW

end MuThree.Application.FlagPhysicalOrder
