import Applications.FlagDiskDrawing
import Applications.FlagWebLattice
import Applications.FlagMatchingScalars
import Applications.FlagSignedPresentation

/-! Scalar changes of the integral flower, theta, and each unselected
binary drawing word. The actual double of the matching supplies its
endomorphism ring. The signed LQR generator action supplies the
equivalence separately in every residue field. -/
set_option maxHeartbeats 2000000
noncomputable section
namespace MuThree.Application.FlagDrawingInterpretation
open CategoryTheory Limits Idempotents FlagPhysicalOrder FlagPhysicalFamily
open FlagWeightTheory FlagPhysicalCut FlagMatchingScalars
open MuThree.BinaryGeometry.IntegerPairings MuThree.MixedHom MuThree.FlagLabels MuThree.SmallWebs BinaryRail

noncomputable local instance labelDec {r : ℕ} {ν : List ℕ} : DecidableEq (Label r ν) := Classical.decEq _

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {S : SchubertTheory} {bs : List Bool} {A : Type} [Ring A] {P : Presentation}
variable (H : ReflectedPair P) (through : State P → State H.opposite → A)
variable (Q : Crystal bs) {r : ℕ} {Ports : Type} (arcs : Arcs r Ports)
variable {p : ℕ} [Fact p.Prime] {L : Literature S}
abbrev At (L : Literature S) (bs : List Bool) (p : ℕ) [hp : Fact p.Prime] :=
  L.allWeights _ _ (signed_content bs) p hp.out

/-- Interpret every diagram of this weight over the residue field.
The two word presentations for the rectangular weight are its usual
graded projective and signed foam presentations. The lattice character
law is imposed on *every* integral basis web at the signed boundary. -/
structure Residue (L : Literature S) (p : ℕ) [Fact p.Prime] (drawing : Option Q.Other) where
  C : Type
  [cat : Category.{0} C]
  [add : Preadditive C]
  [bip : HasFiniteBiproducts C]
  [lin : Linear (ZMod p) C]
  object : Option Q.Other → C
  maps : FoamOrderClassification.Fiber (K:=ZMod p) H through (object drawing) (object none)
  words : FlagSignedPresentation.Words (Q.name none).val C (At L bs p).A (ZMod p)
  circle : CircleLaw
  turned : FlagMatchingScalars.Fiber circle arcs (ZMod p) (object none)
  system : FlagWebLattice.System Q (At L bs p).cyclotomic
  integralWebs : FlagWebLattice.Webs system (fun v=>
    (FlagSignedPresentation.equivalence words).functor.obj ((toKaroubi C).obj (object v)))
attribute [instance] Residue.cat Residue.add Residue.bip Residue.lin

/-- Raw evaluation of the local diagrams with either global orientation,
before fitting orientations have been counted or a projector chosen. -/
structure Drawing (L : Literature S) (disk : DualDrawing) where
  drawing : Option Q.Other
  faces : FlagDiskDrawing.Coordinates (drawing.elim (cups bs.length) Q.dual) disk
  rational : FoamOrderClassification.Fiber (K:=ℚ) H through (Q.object drawing) (Q.object none)
  residue (p : ℕ) (hp : p.Prime) : letI : Fact p.Prime:=⟨hp⟩
    Residue H through Q arcs L p drawing

variable {H through Q arcs} {disk : DualDrawing} {n : ℕ} {B : Pair n}

def rational (E : Drawing B.hom B.through Q arcs L disk) : Interpreted Q B := ⟨E.drawing,E.rational⟩

def field (E : Drawing B.hom B.through Q arcs L disk) (p : ℕ) (hp : p.Prime) :
    letI : Fact p.Prime:=⟨hp⟩
    FlagWeightTheory.Fibre (rational E).model (At L bs p) := by
  letI : Fact p.Prime:=⟨hp⟩
  let J:=E.residue p hp
  let e:=FlagSignedPresentation.equivalence J.words
  exact {
    field:=⟨J.C,J.object E.drawing,J.object none,J.maps⟩
    equivalence:=e
    forward:=e.functor.additive_of_preserves_binary_products
    backward:=e.inverse.additive_of_preserves_binary_products
    evaluation:=fun v=>(toKaroubi J.C).obj (J.object v)
    matching:=Iso.refl _
    web:=Iso.refl _
    stable:=FlagWebLattice.stable J.system J.integralWebs
    scalar:=FlagMatchingScalars.ring J.turned }

open FlagPhysicalBoundary

/-- No count or Schubert label indexes this catalogue. The two finite
drawings and every binary word use their own integral Hom compositions,
actual gray partners, and clockwise boundary. -/
structure Charts (F : Realization) (L : Literature S) where
  complexBasis (bs : List Bool) : FlagWebLattice.ComplexBasis bs
  flower : Drawing F.small₂.foam.pair F.small₂.product.through
    ((complexBasis (normalize (smallSigns SmallWebs.flower 0))).crystal) flowerArcs L FlagDiskDrawing.flower
  theta : Drawing F.small₃.foam.pair F.small₃.product.through
    ((complexBasis (normalize (smallSigns SmallWebs.theta 5))).crystal) thetaArcs L FlagDiskDrawing.theta
  binary (w : List Move) : Drawing (F.words w).foam.pair (F.words w).product.through
    ((complexBasis (normalize (binarySigns w))).crystal) (binaryArcs w) L (FlagDiskDrawing.binary w)

variable {F : Realization} (E : Charts F L)

def Charts.crystal (E : Charts F L) (bs : List Bool) : Crystal bs :=
  (E.complexBasis bs).crystal

/-- Data selected from one actual drawing, together with its boundary
roster and model of the upper web's disk. -/
structure Witness (n : ℕ) where
  bs : List Bool
  boundary : FlagOriginal.Boundary bs n
  pair : Pair n
  k : ℕ
  Ports : Type
  arcs : Arcs k Ports
  upper : DualDrawing
  chart : Drawing pair.hom pair.through (E.crystal (normalize bs)) arcs L upper

def selected : (n : ℕ) → 2≤n → Witness E n
  | 0, hn => by omega
  | 1, hn => by omega
  | 2, _ => ⟨_,.flower both_small.2.2.1,flowerPair F.small₂,_,_,flowerArcs,_,E.flower⟩
  | 3, _ => ⟨_,.theta both_small.2.2.2,thetaPair F.small₃,_,_,thetaArcs,_,E.theta⟩
  | k+4, _ =>
    ⟨_,binary_size _ (by omega),wordPair F (k+4) (by omega),_,_,binaryArcs _,_,E.binary _⟩

def cut (n : ℕ) (hn : 2≤n) : FlagOriginal.AlignedCut n S.H :=
  let w:=selected E n hn
  assemble L hn w.bs w.boundary _ (rational w.chart) (field w.chart)

theorem upper_table (n : ℕ) (hn : 2≤n) :
    let w:=selected E n hn
    (cut E n hn).X.upperTable.cols=FlagMatchingTable.tableau (normalize w.bs).length
      (FlagMatchingTable.negative (normalize w.bs)) w.upper.distance := by
  let w:=selected E n hn
  let Q:=E.crystal (normalize w.bs)
  change (Q.name w.chart.drawing).val.cols=_
  rw [Q.russell,w.chart.faces.dist]

end MuThree.Application.FlagDrawingInterpretation
