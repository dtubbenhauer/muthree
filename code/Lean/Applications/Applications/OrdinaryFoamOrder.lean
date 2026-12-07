import Applications.PhysicalFoamOrder
import MuThree.OrdinaryRedDrawing
import MuThree.OrdinaryMixedClosure
import MuThree.StripAxialCut

/-! The ordinary order and full pairing on every actual marking. Both
rank inputs are computed on the coordinate ribbon involutions. The
orientation resolution includes every direction assignment before the
nonfitting terms are discarded. -/
noncomputable section
namespace MuThree.Application.OrdinaryFoamOrder
open Ladder.Axial.Indexed
open StripAxial (ordinary_chain_double)
open RedGenerators RedPigmentMovie UniversalFoam UniversalProduct FoamOrderClassification
open BinaryGeometry.Robert BinaryGeometry.Pairing BinaryGeometry.IntegerPairings MixedHom FoamTrace Pigments
open WebMu.Revised.Algebra

def mixed (K:OrdinaryMixed.Laws) (ms:List Bool) : WebMu.Laurent := Quotient.out (K.closed (@OrdinaryMixed.partner ms) (@OrdinaryMixed.turn ms))

theorem mixed_coeff (K:OrdinaryMixed.Laws) (ms:List Bool) (d:ℤ) :
    WebMu.Laurent.coeff (mixed K ms) d=coefficient (K.closed (@OrdinaryMixed.partner ms) (@OrdinaryMixed.turn ms)) d :=
  congrArg (coefficient · d) (Quotient.out_eq _)

theorem mixed_ranks (K:OrdinaryMixed.Laws) (ms:List Bool) :
    ranks (mixed K ms) (drawing ms).arcs 0=1 ∧ ∀d<0,ranks (mixed K ms) (drawing ms).arcs d=0 := by
  have h:=OrdinaryMixed.physical_top K ms
  have shift:2*((drawing ms).arcs:ℤ)=6*((ms.length:ℤ)+1)+6:=by change 2*((3*(ms.length+1)+3:ℕ):ℤ)=_;omega
  unfold ranks;rw [sub_zero,mixed_coeff,shift,h.1]
  refine ⟨rfl,fun d below=>?_⟩
  rw [mixed_coeff,h.2 _ (by omega)];rfl

def endRanks (F:StripSix.PlanarRules) (ms:List Bool) (d:ℤ) :=
  (F.closed (@StripAxial.partner ms) (@StripAxial.turn ms) (StripSix.headDegree ms-d)).toNat

theorem end_ranks (F:StripSix.PlanarRules) (ms:List Bool) :
    endRanks F ms 0=2 ∧ ∀d<0,endRanks F ms d=0 := by
  obtain ⟨atTop,above⟩:=ordinary_chain_double F ms
  unfold endRanks;rw [sub_zero,atTop]
  exact ⟨rfl,fun d h=>by rw [above _ (by omega)];rfl⟩

variable {K:OrdinaryMixed.Laws} {ms:List Bool} (F:Foams (drawing ms) (mixed K ms))

abbrev terms (m:ℤ) := TermLaw _ (Affine.bitWords (graph ms).e) (RedGrading.fitting (graph ms)) m

private theorem measured {z:ℤ} (T:terms (ms:=ms) z) : z.natAbs=lambda ms := by
  have H:=rationalize_faithful T.resolution
  change z=_ at H
  rw [show T.contribution=_ from funext T.contributes,red_terms] at H
  change z=(lambda ms:Int)*(if T.negative then -1 else 1) at H
  rw [H];cases T.negative <;> simp

theorem full_pairing (R:terms (ms:=ms) (F.pair.compose (proj _ F) (inc _ F))) :
    FullAt F.pair.pair (inc _ F) (proj _ F) (lambda ms) := by
  obtain ⟨ig,pg⟩:=generators_of_degrees (drawing ms) F (mixed_ranks K ms).1 (mixed_ranks K ms).2
  have val:=measured R
  let m:=F.pair.compose (proj _ F) (inc _ F)
  have eqn:m=(lambda ms:ℤ) ∨ m= -(lambda ms:ℤ):=by change m.natAbs=lambda ms at val;omega
  refine ⟨ig,pg,val,?_⟩
  intro v;constructor
  · rintro ⟨p,i,rfl⟩;obtain ⟨a,rfl⟩:=pg p;obtain ⟨b,rfl⟩:=ig i
    change (lambda ms:ℤ)∣ F.pair.compose (scale _ a (proj _ F)) (scale _ b (inc _ F))
    rw [F.pair.left,F.pair.right]
    change (lambda ms:ℤ)∣a*(b*m)
    rcases eqn with h|h
    · exact ⟨a*b,by rw [h];ring⟩
    · exact ⟨-(a*b),by rw [h];ring⟩
  · rintro ⟨a,rfl⟩
    rcases eqn with h|h
    · exact ⟨scale _ a (proj _ F),inc _ F,by rw [F.pair.pair.left,show F.pair.pair.scalar (proj _ F) (inc _ F)=m from rfl,h,_root_.mul_comm]⟩
    · exact ⟨scale _ (-a) (proj _ F),inc _ F,by rw [F.pair.pair.left,show F.pair.pair.scalar (proj _ F) (inc _ F)=m from rfl,h,neg_mul_neg,_root_.mul_comm]⟩

variable {A:Type} [Ring A] {S:StripSix.PlanarRules} (Q:GradedEnd A (endRanks S ms))
variable (T:Product F.universal F.terminal F.pair Q (fixedMiddle (drawing ms)))

theorem order (R:terms (ms:=ms) (F.pair.compose (proj _ F) (inc _ F))) :
    (∀d<0,Subsingleton (Q.group d)) ∧ Nonempty (Integral (lambda ms) (F.pair.compose (proj _ F) (inc _ F)) (T.through (inc _ F) (proj _ F))) := by
  obtain ⟨two,neg⟩:=end_ranks S ms
  let D:=drawing ms
  let basis:=(degreeBasis Q).reindex (finCongr two)
  have close:unit (F.closed.trace (F.C.ident _)):=F.closed.unit_ident (unit_evaluation _)
  have prim:=UniversalProduct.primitive F.universal F.terminal F.pair T neg (gray_middle D) _ (path (graph ms)) (movie_degree D)
    F.closed.trace F.closed.linear close
  exact ⟨below_zero Q neg,classify basis (two_fits ms) (measured R) (T.stack ..) prim⟩

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

universe v u
variable {k:Type} [Field k] {C:Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C] [Linear k C]

theorem field_objects (R:terms (ms:=ms) (F.pair.compose (proj _ F) (inc _ F))) {X M:C}
    (B:Fiber (K:=k) F.pair T.through X M) (ℓ:ℕ) [CharP k ℓ] :
    (ℓ∣lambda ms → Indecomposable ((toKaroubi C).obj X)) ∧ (¬ℓ∣lambda ms → SplitResult X M) := by
  obtain ⟨D⟩:=(order F Q T R).2
  exact residue F.pair T.through (inc _ F) (proj _ F) D B ℓ

end MuThree.Application.OrdinaryFoamOrder
