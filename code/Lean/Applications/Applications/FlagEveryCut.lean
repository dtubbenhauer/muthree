import Applications.FlagSignedPresentation
import Applications.FlagSplitCharacters
import Applications.FlagDiskDrawing
import Applications.FlagMatchingScalars
import Applications.OrdinaryDiskDual

/-! The fixed canonical-flow pair at any clockwise cut of the original
ordinary, flower, theta or binary web. The integer of an unrestricted
binary word is computed by its actual two caps and transfer row. -/
noncomputable section
namespace MuThree.Application.FlagEveryCut
open CategoryTheory Idempotents Limits FlagKwon FlagOriginal FlagPhysicalCut FlagWeightTheory
open FlagPhysicalOrder FlagPhysicalFamily FlagTableSize FlagMatchingScalars
open PermutationRank MuThree.FlagLabels
open BinaryRail BinaryRail.Orientations MuThree.BinaryGeometry
open Cells Census Fitting Robert FoamSites Traversal
noncomputable local instance labelDec {r : ℕ} {ν : List ℕ} : DecidableEq (Label r ν) := Classical.decEq _

abbrev wordCount (w : List Move) := rightCap (w.foldl step (2,1))

private theorem row_lower (w : List Move) (a b : ℕ) (h : 2≤a) (k : 1≤b) :
    2≤(w.foldl step (a,b)).1 ∧ 1≤(w.foldl step (a,b)).2 := by
  induction w generalizing a b with
  | nil => exact ⟨h,k⟩
  | cons m w ih =>
    cases m <;> simp only [List.foldl_cons,step] <;> apply ih <;> omega

theorem wordCount_bound (w : List Move) : 4≤wordCount w := by
  have := row_lower w 2 1 (by decide) (by decide)
  unfold wordCount rightCap
  omega

theorem word_census (w : List Move) : ((allOrientations w).items.filter (fits w)).length=wordCount w := by
  classical
  let xs:=(allOrientations w).items.filter (fits w)
  let ys:=closed w
  have levels {φ} : φ∈xs ↔ ActualLevels _ φ := by simp [xs,fits,(allOrientations w).full]
  let f (φ : {φ // φ∈xs}) : {v // v∈ys} :=
    ⟨(encode w φ.val).restrict,Assignment.restrict_mem _ ((encode_levels _ _).mp (levels.mp φ.property))⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b eqn
      have e:=congrArg (fun x=>restore w (Subtype.val x)) eqn
      have ha:=(encode_levels _ _).mp (levels.mp a.property)
      have hb:=(encode_levels _ _).mp (levels.mp b.property)
      change restore w (encode w a.val).restrict=restore w (encode w b.val).restrict at e
      rw [Assignment.restore_restrict _ ha,Assignment.restore_restrict _ hb] at e
      exact Subtype.ext (encode_injective _ _ _ (Option.some.inj e))
    · rintro ⟨v,hv⟩
      obtain ⟨a,fit,eqn⟩:=closed_reconstruct w v hv
      obtain ⟨φ,ok,hφ⟩:=encode_surjective w a fit
      exact ⟨⟨φ,levels.mpr ok⟩,Subtype.ext (by change (encode w φ).restrict=v;rw [hφ,eqn])⟩
  let e := (List.Nodup.getEquiv xs (List.filter_sublist.nodup (allOrientations w).distinct)).trans
    ((Equiv.ofBijective f bij).trans (List.Nodup.getEquiv ys (closed_nodup _)).symm)
  have sizes : xs.length=ys.length:=by simpa using Fintype.card_congr e
  have caps := cap_counts
  simp only [Prod.mk.injEq] at caps
  have left : counts leftEnd=(2,1):=by simp [counts,leftEnd,caps]
  have line:=transfer_word w leftEnd
  rw [left] at line
  change xs.length=rightCap _
  rw [sizes,←line]
  simp [ys,closed,length_glue,counts,rightCap,caps,Nat.mul_comm]

/-- Integral saturated order for every binary word, before a boundary
cut or residue characteristic has been selected. -/
def wordPair (F : Realization) (w : List Move) : Pair (wordCount w) := by
  let B:=F.words w
  let z:=B.foam.pair.compose (UniversalBinary.proj B.foam) (UniversalBinary.inc B.foam)
  have measured : z.natAbs=wordCount w := by
    have h:=MuThree.MixedHom.rationalize_faithful B.terms.resolution
    rw [show B.terms.contribution=_ from funext B.terms.contributes,MuThree.MixedHom.red_terms,word_census] at h
    change z=_ at h
    rw [h]
    cases B.terms.negative <;> simp
  let b:=(UniversalProduct.degreeBasis B.endomorphisms).reindex (finCongr (BinaryOrder.end_degrees F.bracket w).1)
  have prim:=(BinaryOrder.unshifted B.foam B.endomorphisms B.product).2
  let order:=(FoamOrderClassification.classify b (by have:=wordCount_bound w;omega) measured
    (B.product.stack ..) prim).some
  exact ⟨B.A,B.foam.P,B.foam.pair,B.product.through,UniversalBinary.inc B.foam,UniversalBinary.proj B.foam,order⟩

/-- Scalar change for every graded projective at one rectangular weight.
Both legs act on the same integral object for every signed basis diagram. -/
structure BaseChange {n r : ℕ} {ν : List ℕ} {B : Pair n} {S : SchubertTheory}
    {p : ℕ} [Fact p.Prime] {N : ∀t : Label r ν,Native t.val} (G : Generic B r ν)
    (T : Weight S r ν p N) (evaluate : G.basis.Web→Karoubi T.A) where
  O : Type
  [catO : Category.{0} O]
  K : Type
  [catK : Category.{0} K]
  reduce : O ⥤ Karoubi T.A
  generic : O ⥤ K
  extend : Karoubi G.fibre.C ⥤ K
  character : K → Label r ν → ℤ → ℕ
  iso (X Y : K) (h : X≅Y) : character X=character Y
  ordinary (X) : character (extend.obj X)=G.basis.ordinary.char X
  lift : Karoubi T.A → O
  section_ (x) : reduce.obj (lift x)≅x
  unique (x y : O) (h : reduce.obj x≅reduce.obj y) : Nonempty (x≅y)
  brauer (x) : T.cyclotomic.char x=character (generic.obj (lift x))
  integral (v : G.basis.Web) : O
  ordinaryWeb (v) : generic.obj (integral v)≅extend.obj (G.basis.object v)
  residueWeb (v) : reduce.obj (integral v)≅evaluate v
attribute [instance] BaseChange.catO BaseChange.catK

theorem BaseChange.stable {n r : ℕ} {ν : List ℕ} {B : Pair n} {S : SchubertTheory}
    {p : ℕ} [Fact p.Prime] {N : ∀t : Label r ν,Native t.val} {G : Generic B r ν}
    {T : Weight S r ν p N} {evaluate} (U : BaseChange G T evaluate) (v : G.basis.Web) :
    T.cyclotomic.char (evaluate v)=G.basis.ordinary.char (G.basis.object v) := by
  obtain ⟨e⟩:=U.unique (U.lift (evaluate v)) (U.integral v) (U.section_ _ ≪≫ (U.residueWeb v).symm)
  exact (U.brauer _).trans ((U.iso _ _ (U.generic.mapIso e ≪≫ U.ordinaryWeb v)).trans (U.ordinary _))

/-- The generic signed basis at any cut over the rational coefficient
field, obtained by descending the actual ordinary objects and MPT's
unshifted occurrence in the complex signed web basis. -/
def genericCut {n r : ℕ} {ν : List ℕ} {B : Pair n} (slots : ν.length=2*r) (M : Medium B ℚ)
    {E : Type} [Category.{0} E] [Preadditive E] [HasFiniteBiproducts E] (F : Karoubi M.C ⥤ Karoubi E) [F.Additive]
    (T : FlagSplitCharacters.Comparison ℂ F) (P : FlagOrderMultiplicity.Ordinary (Label r ν) E) {W : Type}
    (object : W → Karoubi M.C) (overC : W→Karoubi E) (base : ∀v,F.obj (object v)≅overC v)
    (label : W→Label r ν) (inj : Function.Injective label) (mpt : ∀v,0<P.char (overC v) (label v) 0)
    (R V : W) (matching : object R≅(toKaroubi _).obj M.matching) (web : object V≅(toKaroubi _).obj M.web) :
    Generic B r ν :=
  ⟨slots,M,⟨W,object,label,inj,FlagSplitCharacters.ordinary ℂ F T P,
    fun v=>FlagSplitCharacters.own ℂ F T P (base v) (mpt v)⟩,R,V,matching,web⟩

/-- The same signed integral word comparison as 4C.1, and scalar
extension of the actually drawn two webs. The matching is turned with
the dart diagram supplied by this cut. -/
structure FieldInterpretation {n r k : ℕ} {P : Type} {ν : List ℕ} {B : Pair n} {S : SchubertTheory}
    {p : ℕ} [Fact p.Prime] {N : ∀t : Label r ν,Native t.val} (G : Generic B r ν)
    (T : Weight S r ν p N) (A : Arcs k P) where
  medium : Medium B (ZMod p)
  words : FlagSignedPresentation.Words (G.basis.label G.R).val medium.C T.A (ZMod p)
  evaluation : G.basis.Web → Karoubi medium.C
  matching : evaluation G.R ≅ (toKaroubi medium.C).obj medium.matching
  web : evaluation G.W ≅ (toKaroubi medium.C).obj medium.web
  baseChange : BaseChange G T (fun v=>(FlagSignedPresentation.equivalence words).functor.obj (evaluation v))
  circle : CircleLaw
  turned : FlagMatchingScalars.Fiber circle A (ZMod p) medium.matching


def FieldInterpretation.fibre {n r k : ℕ} {P : Type} {ν : List ℕ} {B : Pair n} {S : SchubertTheory}
    {p : ℕ} [Fact p.Prime] {N : ∀t : Label r ν,Native t.val} {G : Generic B r ν}
    {T : Weight S r ν p N} {A : Arcs k P} (D : FieldInterpretation G T A) : Fibre G T where
  field:=D.medium
  equivalence:=FlagSignedPresentation.equivalence D.words
  forward:=(FlagSignedPresentation.equivalence D.words).functor.additive_of_preserves_binary_products
  backward:=(FlagSignedPresentation.equivalence D.words).inverse.additive_of_preserves_binary_products
  evaluation:=D.evaluation
  matching:=D.matching
  web:=D.web
  stable:=D.baseChange.stable
  scalar:=FlagMatchingScalars.ring D.turned

/-- All field interpretations of a single rational web at a fixed
clockwise boundary cut. No permutations, Brauer coefficients or
residue indecomposability assertions occur in the data. -/
structure Fields {n r k : ℕ} {P : Type} {ν : List ℕ} {B : Pair n} {S : SchubertTheory}
    (L : Literature S) (G : Generic B r ν) (valid : SignedContent r ν) (A : Arcs k P) where
  atPrime (p : ℕ) (hp : p.Prime) : letI : Fact p.Prime:=⟨hp⟩
    FieldInterpretation G (L.allWeights _ _ valid p hp) A

variable {S : SchubertTheory} (L : Literature S) {n r k : ℕ} {P : Type} {ν : List ℕ}

def Conclusion {B : Pair n} (G : Generic B r ν) : Prop :=
  let X:=fixed G L.native
  LongestDecreasingBound (FlagLongest.word X.lower.w) 3 ∧ LongestDecreasingBound (FlagLongest.word X.upper.w) 3 ∧
  ∀p,p.Prime → S.KL _ p X.lower.w X.upper.w=if p∣n then FlagMultiplicity.one else 0

theorem every_cut {B : Pair n} (G : Generic B r ν) (valid : SignedContent r ν) {A : Arcs k P}
    (values : Fields L G valid A) (hn : n≠0) : Conclusion L G := by
  refine ⟨(avoiding L.RS _).1,(avoiding L.RS _).2,?_⟩
  intro p hp
  letI : Fact p.Prime:=⟨hp⟩
  let T:=L.allWeights _ _ valid p hp
  let M:=realization G hn T (values.atPrime p hp).fibre
  exact (every_prime G L.native L.RS M).2.2

/-- At an arbitrary clockwise cut of an aligned chain of pairs the cyclic
rotation is applied to *individual legs*, including odd rotations which
split an arc. Either bipartite orientation is permitted. -/
def rotate (bs : List Bool) (j : ℕ) (rev : Bool) := (weights (bs.map (fun b=>b ^^ rev))).rotate j

theorem rotated_content (bs : List Bool) (j : ℕ) (rev : Bool) : SignedContent bs.length (rotate bs j rev) := by
  let a:=bs.map (fun b=>b ^^ rev)
  have h:=signed_content a
  refine ⟨by simpa [rotate,a] using h.slots,?_,?_⟩
  · exact (List.rotate_perm (weights a) j).sum_eq.trans (by simpa [a] using h.total)
  · intro x hx
    exact h.entries x ((List.rotate_perm (weights a) j).mem_iff.mp hx)

theorem binary (F : Realization) (w : List Move) (j : ℕ) (rev : Bool)
    (G : Generic (wordPair F w) (FlagPhysicalBoundary.binarySigns w).length (rotate (FlagPhysicalBoundary.binarySigns w) j rev))
    (M : Fields L G (rotated_content _ _ _) (binaryArcs w)) : Conclusion L G :=
  every_cut L G _ M (by have:=wordCount_bound w;omega)

theorem flower (F : Realization) (j : ℕ) (rev : Bool)
    (G : Generic (flowerPair F.small₂) (FlagPhysicalBoundary.smallSigns SmallWebs.flower 0).length
      (rotate (FlagPhysicalBoundary.smallSigns SmallWebs.flower 0) j rev))
    (M : Fields L G (rotated_content _ _ _) flowerArcs) : Conclusion L G :=
  every_cut L G _ M (by decide)

theorem theta (F : Realization) (j : ℕ) (rev : Bool)
    (G : Generic (thetaPair F.small₃) (FlagPhysicalBoundary.smallSigns SmallWebs.theta 5).length
      (rotate (FlagPhysicalBoundary.smallSigns SmallWebs.theta 5) j rev))
    (M : Fields L G (rotated_content _ _ _) thetaArcs) : Conclusion L G :=
  every_cut L G _ M (by decide)


section Ordinary
open OrdinaryCutWindow OrdinaryBoundary

private def signEquiv {U : Type} (mate : U → U) (sign : U → Bool)
    (inv : ∀x,mate (mate x)=x) (opp : ∀x,sign (mate x)=!(sign x)) :
    U ≃ {x // sign x=false} × Bool where
  toFun x := (if h:sign x=true then ⟨mate x,by simp [opp,h]⟩ else ⟨x,by simpa using h⟩,sign x)
  invFun z := if z.2 then mate z.1 else z.1
  left_inv x:=by cases h:sign x <;> simp [h,inv]
  right_inv := by rintro ⟨⟨x,h⟩,b⟩;cases b <;> simp [h,opp,inv]

def ordinaryArcs {ms : List Bool} (B : Cut ms) (rev : Bool) : Arcs (arcs ms) (Index ms) := by
  classical
  let f:=signEquiv (mate B) (neg B rev) (mate_mate B) (opposite_sign B rev)
  have size : Fintype.card {x // neg B rev x=false}=arcs ms:=by
    have h:=Fintype.card_congr f
    simp only [Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,legs] at h
    omega
  let e:=Fintype.equivFinOfCardEq size
  refine ⟨mate B,f.trans (e.prodCongr (Equiv.refl Bool)),?_⟩
  intro x
  cases h:neg B rev x <;>
    simp [f,signEquiv,h,opposite_sign,mate_mate]

def ordinaryWeights {ms : List Bool} (B : Cut ms) (rev : Bool) := List.ofFn (weight B rev)

theorem ordinary_content {ms : List Bool} (B : Cut ms) (rev : Bool) :
    SignedContent (arcs ms) (ordinaryWeights B rev) := by
  classical
  refine ⟨by exact List.length_ofFn,?_,?_⟩
  · let f:=signEquiv (mate B) (neg B rev) (mate_mate B) (opposite_sign B rev)
    have n : Fintype.card {x // neg B rev x=false}=arcs ms:=by
      have h:=Fintype.card_congr f
      simp only [Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,legs] at h
      omega
    have e : (∑j : Index ms,weight B rev j)=∑j : {x // neg B rev x=false} × Bool,(if j.2 then 2 else 1 : ℕ) := by
      apply Fintype.sum_equiv f
      intro i
      rfl
    rw [ordinaryWeights,List.sum_ofFn,e,Fintype.sum_prod_type]
    simp [n,Nat.mul_comm]
  · intro j hj
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hj
    unfold weight
    split <;> simp

open MuThree.Ladder.Axial.Indexed RedGenerators RedPigmentMovie UniversalProduct
open OrdinaryFoamOrder
structure ChainData (ms : List Bool) where
  A : Type
  [ring : Ring A]
  mixedLaw : OrdinaryMixed.Laws
  spider : StripSix.PlanarRules
  foams : Foams (drawing ms) (mixed mixedLaw ms)
  graded : GradedEnd A (endRanks spider ms)
  product : Product foams.universal foams.terminal foams.pair graded (fixedMiddle (drawing ms))
  rule : terms (ms:=ms) (foams.pair.compose (RedGenerators.proj _ foams) (RedGenerators.inc _ foams))
attribute [instance] ChainData.ring

def ChainData.pair {ms} (F : ChainData ms) : Pair (lambda ms) :=
  FlagPhysicalOrder.ordinary F.foams F.graded F.product F.rule

/-- Any original chain, any marking, either orientation and any actual
starting gray ray (including a cut inside a matched pair). -/
theorem ordinary {ms : List Bool} (F : ChainData ms) (s : OrdinaryDualRoutes.Sector ms) (rev : Bool)
    (G : Generic F.pair (arcs ms) (ordinaryWeights (starting s) rev))
    (M : Fields L G (ordinary_content _ _) (ordinaryArcs (starting s) rev)) : Conclusion L G :=
  every_cut L G _ M (by have:=two_fits ms;omega)

end Ordinary


/-- Region charts of the characteristic-zero basis at the cut. Russell's
one-leg box rule applies to every diagram at that boundary. The two
equalities interpret the physically drawn webs among those diagrams. -/
structure Readings {n r : ℕ} {ν : List ℕ} {B : Pair n} (G : Generic B r ν)
    (lower upper : DualDrawing) where
  drawing : G.basis.Web → DualDrawing
  russell (v) : (G.basis.label v).val.cols=
    FlagMatchingTable.tableau r (fun j=>decide (ν[j]?.getD 0=2)) (drawing v).distance
  matching : FlagDiskDrawing.Coordinates (drawing G.R) lower
  web : FlagDiskDrawing.Coordinates (drawing G.W) upper

def ReadConclusion {n r : ℕ} {ν : List ℕ} {B : Pair n} (G : Generic B r ν) (lo hi : DualDrawing) : Prop :=
  (G.basis.label G.R).val.cols=FlagMatchingTable.tableau r (fun j=>decide (ν[j]?.getD 0=2)) lo.distance ∧
  (G.basis.label G.W).val.cols=FlagMatchingTable.tableau r (fun j=>decide (ν[j]?.getD 0=2)) hi.distance ∧
  Conclusion L G

theorem with_reading {B : Pair n} {G : Generic B r ν} {lo hi : DualDrawing} (read : Readings G lo hi)
    (result : Conclusion L G) : ReadConclusion L G lo hi :=
  ⟨by rw [read.russell,read.matching.dist],by rw [read.russell,read.web.dist],result⟩

/-- Rotate the chosen initial physical sector, with the same clockwise
orientation as the stored rim cycle; all sector queries are periodic. -/
def reroot (D : DualDrawing) (legs start : ℕ) : DualDrawing :=
  ⟨D.Faces,D.adjacent,fun j=>D.sector ((start+j)%legs)⟩

theorem binary_at_cut (F : Realization) (w : List Move) (j : ℕ) (rev : Bool)
    (G : Generic (wordPair F w) (FlagPhysicalBoundary.binarySigns w).length (rotate (FlagPhysicalBoundary.binarySigns w) j rev))
    (M : Fields L G (rotated_content _ _ _) (binaryArcs w))
    (reads : let r:=(FlagPhysicalBoundary.binarySigns w).length; Readings G
      (reroot (cups r) (2*r) j) (reroot (FlagDiskDrawing.binary w) (2*r) j)) :
    let r:=(FlagPhysicalBoundary.binarySigns w).length
    ReadConclusion L G (reroot (cups r) (2*r) j) (reroot (FlagDiskDrawing.binary w) (2*r) j) :=
  with_reading L reads (binary L F w j rev G M)

theorem flower_at_cut (F : Realization) (j : ℕ) (rev : Bool)
    (G : Generic (flowerPair F.small₂) (FlagPhysicalBoundary.smallSigns SmallWebs.flower 0).length
      (rotate (FlagPhysicalBoundary.smallSigns SmallWebs.flower 0) j rev))
    (M : Fields L G (rotated_content _ _ _) flowerArcs)
    (reads : Readings G (reroot (cups 6) 12 j) (reroot FlagDiskDrawing.flower 12 j)) :
    ReadConclusion L G (reroot (cups 6) 12 j) (reroot FlagDiskDrawing.flower 12 j) :=
  with_reading L reads (flower L F j rev G M)

theorem theta_at_cut (F : Realization) (j : ℕ) (rev : Bool)
    (G : Generic (thetaPair F.small₃) (FlagPhysicalBoundary.smallSigns SmallWebs.theta 5).length
      (rotate (FlagPhysicalBoundary.smallSigns SmallWebs.theta 5) j rev))
    (M : Fields L G (rotated_content _ _ _) thetaArcs)
    (reads : Readings G (reroot (cups 9) 18 j) (reroot FlagDiskDrawing.theta 18 j)) :
    ReadConclusion L G (reroot (cups 9) 18 j) (reroot FlagDiskDrawing.theta 18 j) :=
  with_reading L reads (theta L F j rev G M)

open OrdinaryCutWindow OrdinaryBoundary OrdinaryCutDepth

def ordinaryWebDrawing {ms : List Bool} (B : Cut ms) : DualDrawing :=
  ⟨_,OrdinaryDiskDual.graph ms,fun j=>OrdinaryDualRoutes.Region.sector (sectorBefore B j)⟩

/-- A sector just before j is a pocket precisely when the previous leg
and leg j are the endpoints of the same adjacent arc. The center is the
remaining region of the disk. Pockets are indexed by their starting
physical legs, so that the chart also handles a cut within a pair. -/
abbrev Pocket {ms : List Bool} (B : Cut ms) := {a : Index ms // mate B a=OrdinaryCutWindow.advance a}

def pocketBefore {ms : List Bool} (B : Cut ms) (j : ℕ) : Option (Pocket B) :=
  let a:=atIndex ms (legs ms+j-1)
  if h:mate B a=OrdinaryCutWindow.advance a then some ⟨a,h⟩ else none

def ordinaryCups {ms : List Bool} (B : Cut ms) : DualDrawing where
  Faces:=Option (Pocket B)
  adjacent:=⟨fun a b=>(a=none ∧ b≠none) ∨ (b=none ∧ a≠none),fun _ _=>Or.symm,
    fun _ h=>by rcases h with h|h <;> exact h.2 h.1⟩
  sector:=pocketBefore B

theorem ordinary_at_cut {ms : List Bool} (F : ChainData ms) (s : OrdinaryDualRoutes.Sector ms) (rev : Bool)
    (G : Generic F.pair (arcs ms) (ordinaryWeights (starting s) rev))
    (M : Fields L G (ordinary_content _ _) (ordinaryArcs (starting s) rev))
    (reads : Readings G (ordinaryCups (starting s)) (ordinaryWebDrawing (starting s))) :
    ReadConclusion L G (ordinaryCups (starting s)) (ordinaryWebDrawing (starting s)) :=
  with_reading L reads (ordinary L F s rev G M)


/-- The complete leg-by-leg weight at a cut, read directly on the
physical boundary, with either bipartite coloring. -/
def legWeight (rev color : Bool) : ℕ := if color ^^ rev then 2 else 1

def smallLegWeights (W : SmallWebs.Web) (first j : ℕ) (rev : Bool) :=
  ((((SmallWebs.walk W first).filter (·<W.b)).reverse.map (fun i=>legWeight rev W.coloring[i]!)).rotate j)

set_option maxRecDepth 15000 in
theorem small_cut_weights (j : ℕ) (rev : Bool) :
    smallLegWeights SmallWebs.flower 0 j rev=rotate (FlagPhysicalBoundary.smallSigns SmallWebs.flower 0) j rev ∧
    smallLegWeights SmallWebs.theta 5 j rev=rotate (FlagPhysicalBoundary.smallSigns SmallWebs.theta 5) j rev := by
  unfold rotate smallLegWeights
  constructor <;> apply congrArg (fun a : List ℕ=>a.rotate j) <;> cases rev <;> native_decide

private theorem leg_list_weights (w : List Move) (xs : List (Matching.MarkedCorner (ofWord w))) (rev : Bool) :
    ((xs.flatMap (fun c=>[(c,Matching.End.right),(c,Matching.End.left)])).map (fun t=>legWeight rev (Planar.openColor (ofWord w) (.leaf t))))=
    weights (xs.map (fun c=>Planar.openColor (ofWord w) (.leaf (c,Matching.End.right)) ^^ rev)) := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    have diff:=FlagPhysicalBoundary.opposite w c
    simp only [List.flatMap_cons,List.map_append,List.map_cons,List.map_nil,weights] at ih ⊢
    rw [ih]
    cases a:Planar.openColor (ofWord w) (.leaf (c,Matching.End.right)) <;>
      cases b:Planar.openColor (ofWord w) (.leaf (c,Matching.End.left)) <;> cases rev <;>
      first | rfl | exact (diff (a.trans b.symm)).elim

theorem binary_cut_weights (w : List Move) (j : ℕ) (rev : Bool) :
    ((FlagDiskDrawing.legs w).map (fun t=>legWeight rev (Planar.openColor (ofWord w) (.leaf t)))).rotate j=
      rotate (FlagPhysicalBoundary.binarySigns w) j rev := by
  unfold FlagDiskDrawing.legs rotate FlagPhysicalBoundary.binarySigns
  rw [leg_list_weights,List.map_map]
  rfl

private theorem advance_twice {ms : List Bool} (x : Index ms) :
    OrdinaryCutWindow.advance (OrdinaryCutWindow.advance x)≠x := by
  let N:=OrdinaryCutWindow.legs ms
  have large : 4≤N:=by unfold N OrdinaryCutWindow.legs arcs;omega
  have hx := x.isLt
  intro eqn
  have bad:=congrArg Fin.val eqn
  simp only [OrdinaryCutWindow.advance] at bad
  split at bad <;> rename_i h <;> split at bad <;> simp_all [N] <;> omega

/-- Exactly one endpoint of each actual matching arc starts its pocket
in the clockwise boundary. These regions are counted in the cut chart
itself, including the arc whose pocket straddles the numbering origin. -/
theorem pocket_count {ms : List Bool} (B : Cut ms) : Fintype.card (Pocket B)=arcs ms := by
  classical
  let s (x : Index ms):=decide (mate B x≠OrdinaryCutWindow.advance x)
  have opp (x : Index ms) : s (mate B x)=!(s x) := by
    rcases adjacent B x with f|g
    · have neq : x≠OrdinaryCutWindow.advance (mate B x):=by rw [f];exact (advance_twice x).symm
      unfold s
      rw [mate_mate]
      rw [show decide (mate B x≠OrdinaryCutWindow.advance x)=false from decide_eq_false (fun h=>h f)]
      exact decide_eq_true neq
    · have neq : mate B x≠OrdinaryCutWindow.advance x := by intro h;rw [h] at g;exact advance_twice x g
      unfold s
      rw [mate_mate]
      simp [g,neq]
  let f:=signEquiv (mate B) s (mate_mate B) opp
  let e : {x // s x=false} ≃ Pocket B:=Equiv.subtypeEquivRight (fun x=>by simp [s])
  have h:=Fintype.card_congr f
  rw [Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,Fintype.card_congr e] at h
  change 2*arcs ms=_ at h
  omega

end MuThree.Application.FlagEveryCut

/-! The arbitrary web of Proposition 4D.1. The only original
paper-specific hypotheses on W are the two negative integral Hom
vanishings and its actual rank-one integral pairing with the matching. -/
noncomputable section
namespace MuThree.Application.FlagEveryCut
open CategoryTheory Idempotents Limits FlagKwon FlagPhysicalCut FlagWeightTheory
open FlagPhysicalFamily FlagTableSize FlagMatchingScalars FlagMissingMatching
open FlagOriginal FlagRoute FlagMultiplicity FlagOrderMultiplicity
open MuThree.BinaryGeometry.Pairing MuThree.MixedHom MuThree.FlagLabels
open scoped TensorProduct
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
noncomputable local instance genLabelDec {r : ℕ} {ν : List ℕ} : DecidableEq (Label r ν) := Classical.decEq _

/-- The two homogeneous mixed integral Hom groups at negative degrees.
The group at d is named by morphism degree, before scalar extension. -/
structure MixedGroups where
  inc (d : ℤ) : Type
  pr (d : ℤ) : Type
  [incAdd (d) : AddCommGroup (inc d)]
  [prAdd (d) : AddCommGroup (pr d)]
  incBelow (d) : d<0 → Subsingleton (inc d)
  prBelow (d) : d<0 → Subsingleton (pr d)
attribute [instance] MixedGroups.incAdd MixedGroups.prAdd

/-- Generic graded Krull--Schmidt classification, its homogeneous
scalar extension, and a splitting of W. The two groups use opposite
shifts when the matching is the source or the target. -/
structure SplitModel {I : Type} [DecidableEq I] (K : Type) [Field K] {C : Type} [Category.{0} C]
    [Preadditive C] [HasFiniteBiproducts C] [Linear K C] (Q : MixedGroups) (F : IntegralPair) (W R : C) where
  maps : FlagMissingMatching.Fibre K F W R
  models : GradedModels I C
  shift (t : ℤ) : C ⥤ C
  moved (i : I) (t : ℤ) : models.obj i t ≅ (shift t).obj (models.obj i 0)
  classify (V : C) : Indecomposable V → ∃i t,Nonempty (V ≅ models.obj i t)
  decomposition : Split I W
  named (j) : decomposition.object j ≅ models.obj (decomposition.label j) (decomposition.shift j)
  incChange (d : ℤ) : K ⊗[ℤ] Q.inc d ≃ₗ[K] ((shift d).obj R ⟶ W)
  prChange (d : ℤ) : K ⊗[ℤ] Q.pr (-d) ≃ₗ[K] (W ⟶ (shift d).obj R)

variable {I K C : Type} [DecidableEq I] [Field K] [Category.{0} C] [Preadditive C] [HasFiniteBiproducts C] [Linear K C]
    {Q : MixedGroups} {F : IntegralPair} {W R : C}

def normalizedLabels (M : SplitModel (I:=I) K Q F W R) (i : I) (e : R ≅ M.models.obj i 0) :
    FlagMissingMatching.Labels M.decomposition R i := by
  apply from_graded M.decomposition i M.models e M.named
  · intro d hd f
    let eqn:=M.moved i d ≪≫ (M.shift d).mapIso e.symm
    haveI:=Q.incBelow d hd
    have h:eqn.inv ≫ f=0:=(M.incChange d).symm.injective (Subsingleton.elim _ _)
    simpa using congrArg (fun g=>eqn.hom ≫ g) h
  · intro d hd f
    let eqn:=M.moved i d ≪≫ (M.shift d).mapIso e.symm
    haveI:=Q.prBelow (-d) (by omega)
    have h:f ≫ eqn.hom=0:=(M.prChange d).symm.injective (Subsingleton.elim _ _)
    simpa using congrArg (fun g=> g ≫ eqn.inv) h

def adjacentArcs (r : ℕ) : Arcs r (Fin r × Bool) :=
  ⟨fun z=>(z.1,!z.2),Equiv.refl _,fun _=>rfl⟩

private def scalars {k : ℕ} {P : Type} {A : Arcs k P} {L : CircleLaw} (M : FlagMatchingScalars.Fiber L A K R) :
    End R ≃+* K := (OrderCategory.karEnd R).symm.trans (FlagMatchingScalars.ring M)

theorem summands_scalar {k : ℕ} {P : Type} {A : Arcs k P} {L : CircleLaw} (M : FlagMatchingScalars.Fiber L A K R) :
    (𝟙 R : End R)≠0 ∧ Indecomposable R ∧ ∀f : End R,∃k : K,f=k • 𝟙 R := by
  let e:=scalars M
  have nz:(𝟙 R : End R)≠0 := by
    intro h
    change (1:End R)=0 at h
    have eqn:=congrArg e h
    rw [map_one,map_zero] at eqn
    exact one_ne_zero eqn
  refine ⟨nz,OrderCategory.indecomposable_of_idempotents _ nz (fun f h=>?_),fun f=>?_⟩
  · have hsq:e f*e f=e f:=by rw [←map_mul,h]
    have product : e f * (e f - 1)=0 := by rw [mul_sub,hsq,mul_one,sub_self]
    rcases mul_eq_zero.mp product with x|x
    · exact Or.inl (e.injective (x.trans (map_zero e).symm))
    · exact Or.inr (e.injective ((sub_eq_zero.mp x).trans (map_one e).symm))
  · refine ⟨e f,?_⟩
    have h:=FlagMatchingScalars.cylinder M (e f)
    change ((FlagMatchingScalars.ring M).symm ((FlagMatchingScalars.ring M) ((OrderCategory.karEnd R).symm f))).f=_ at h
    simpa using h

/-- At an aligned boundary the actual generic matching belongs to the
adjacent-cup entry of the whole Russell crystal. The modular coefficients
are tested on the entire cyclotomic weight. -/
theorem arbitrary {S : SchubertTheory} (L : Literature S) {bs : List Bool} (X : Crystal bs)
    {G : IntegralPair} (Q : MixedGroups) {V : X.C} (ord : SplitModel (I:=Label bs.length (weights bs)) ℚ Q G V (X.object none))
    (B₀ : CircleLaw) (zeroFoams : FlagMatchingScalars.Fiber B₀ (adjacentArcs bs.length) ℚ (X.object none))
    (ordinaryBasis : ∀(i : Label bs.length (weights bs)) (s : ℤ) (b : Label bs.length (weights bs)) (d : ℤ),
      X.char.char ((toKaroubi _).obj (ord.models.obj i s)) b d=atom i b (d-s))
    {n p : ℕ} (pos : 0<n) (hp : p.Prime) (dvd : p∣n) {inc pr} (full : FullAt G inc pr n)
    [Fact p.Prime] {E : Type} [Category.{0} E] [Preadditive E] [HasFiniteBiproducts E] [Linear (ZMod p) E]
    {W M : E} (res : SplitModel (I:=Label bs.length (weights bs)) (ZMod p) Q G W M)
    (Bₚ : CircleLaw) (modFoams : FlagMatchingScalars.Fiber Bₚ (adjacentArcs bs.length) (ZMod p) M)
    (words : FlagSignedPresentation.Words (X.name none).val E (L.allWeights _ _ (signed_content bs) p hp).A (ZMod p))
    (graded : let T:=L.allWeights _ _ (signed_content bs) p hp; let B:=FlagSignedPresentation.equivalence words;
      ∀ (a : Label bs.length (weights bs)) (s d : ℤ) (b : Label bs.length (weights bs)),
      T.cyclotomic.char (B.functor.obj ((toKaroubi _).obj (res.models.obj a s))) b d=T.cyclotomic.coefficients.coeff a b (d-s))
    (lattice : let T:=L.allWeights _ _ (signed_content bs) p hp; let B:=FlagSignedPresentation.equivalence words;
      T.cyclotomic.char (B.functor.obj ((toKaroubi _).obj M))=X.char.char ((toKaroubi _).obj (X.object none)))
    (lift : Lift ord.decomposition res.decomposition (L.allWeights _ _ (signed_content bs) p hp).cyclotomic.coefficients) :
    let D:=flagSize bs.length (weights bs)
    let x:=Layered.triples D
    ∃a : Fin res.decomposition.N,let u:=res.decomposition.label a;
      let w:=(FlagOrbitConstruction.orbit (L.native u) (from_content _ _ _ (total_weights bs).1 u.property)).w
      u≠X.name none ∧ (L.allWeights _ _ (signed_content bs) p hp).cyclotomic.coefficients.coeff u (X.name none)=one ∧
      PermutationRank.Strict x w ∧
      LongestDecreasingBound (FlagLongest.word w) 3 ∧ S.KL D p x w=one := by
  let T:=L.allWeights _ _ (signed_content bs) p hp
  let B:=FlagSignedPresentation.equivalence words
  let O:=orbitChart L.RS T (total_weights bs).1
  let x:=X.name none
  obtain ⟨nz,ind,schur⟩:=summands_scalar zeroFoams
  obtain ⟨nzp,indp,_⟩:=summands_scalar modFoams
  obtain ⟨i,s,⟨e⟩⟩:=ord.classify _ ind
  let qiso:=(toKaroubi _).mapIso e
  have eq (b d) : X.char.char ((toKaroubi _).obj (X.object none)) b d=atom i b (d-s) := by
    rw [X.char.invariant _ _ ⟨qiso⟩,ordinaryBasis]
  have appears:=X.own none
  rw [eq] at appears
  have key : i=x ∧ s=0:=by
    by_cases h:i=X.name none <;> by_cases z:s=0 <;> simp_all [atom,x]
  obtain ⟨rfl,rfl⟩:=key
  obtain ⟨b,t,⟨g⟩⟩:=res.classify _ indp
  have iso:=B.functor.mapIso ((toKaroubi _).mapIso g)
  have row (a d) : T.cyclotomic.coefficients.coeff b a (d-t)=atom (X.name none) a d := by
    rw [←graded,←T.cyclotomic.invariant _ _ ⟨iso⟩,lattice,eq,sub_zero]
  have diag:=row b t
  rw [sub_self,T.cyclotomic.coefficients.diagonal] at diag
  have key : b=X.name none ∧ t=0:=by
    by_contra bad
    have nok : ¬(X.name none=b ∧ t=0):=fun e=>bad ⟨e.1.symm,e.2⟩
    simp only [atom,if_neg nok] at diag
    omega
  obtain ⟨rfl,rfl⟩:=key
  let F : Coordinates (flagSize bs.length (weights bs)) p (S.H _) :=
    ⟨T.atlas.full.stage,S.KL _ p,T.character,T.specialize⟩
  obtain ⟨a,ne,coeff,lt,avoids,c⟩:=FlagArbitraryCut.arbitrary L.RS O T.support F rfl full pos dvd ord.maps res.maps nz nzp schur
    ord.decomposition res.decomposition (X.name none) (normalizedLabels ord _ e) (normalizedLabels res _ g)
    T.cyclotomic.coefficients lift (T.reciprocity _) (signAt bs) (cutDimension_eq_dimension bs).symm X.matching_table
  exact ⟨a,ne,coeff,lt,avoids,c⟩

end MuThree.Application.FlagEveryCut
