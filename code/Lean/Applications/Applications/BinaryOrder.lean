import Applications.UniversalProduct
import Applications.UniversalBinary
import MuThree.BinaryDoubleDegree

/-! The integral degree-zero order of the physical doubled binary family
for n≥4. Both the unrestricted degree distribution and the lift of the
primitive reflected product use the *actual* geometric double. -/
set_option maxHeartbeats 1100000
noncomputable section
namespace MuThree.Application.BinaryOrder
open RibbonEvaluation BinaryRail BinaryGeometry BinaryGeometry.Cells BinaryGeometry.FoamMovie
open BinaryGeometry.FoamColors BinaryGeometry.FoamSites BinaryGeometry.IntegerPairings
open BinaryGeometry.Robert BinaryGeometry.Doubled BinaryGeometry.Matching
open UniversalBinary UniversalProduct UniversalFoam Orders FoamTrace Pigments PrismRungs MixedHom
open scoped TensorProduct

def endRanks (K : Laws) (w : List Move) (d : ℤ) :=
  K.closed (partner (ofWord w)) (turnSheet (ofWord w)) ((legNumber w:ℤ)-d)

theorem end_degrees (K : Laws) (w : List Move) : endRanks K w 0=2 ∧ ∀d<0,endRanks K w d=0 := by
  obtain ⟨atTop,above⟩:=DoubleDegree.physical_top K w
  constructor
  · unfold endRanks; rw [sub_zero]; exact atTop
  · intro d hn; unfold endRanks; apply above; omega

def Middle (w : List Move) := ∃! f : Leg (ofWord w)→Root,
  (∀l,f l=f (BinaryGeometry.Matching.matching l)) ∧ ∀l,f l=pigment (ofWord w) (.inserted l .pendant)

variable {A : Type} [Ring A] {S : Spider} {E : PlanarEvaluation S}

abbrev Maps (K : Laws) (w : List Move) (F : Diagrams S E w) (Q : GradedEnd A (endRanks K w)) :=
  Product F.universal F.fiber F.pair Q (Middle w)

/-- `Q.basis` is the integral closed-state basis indexed by the graded
double coefficients; no rank-two premise occurs in this result. -/
theorem unshifted {K : Laws} {w : List Move} (F : Diagrams S E w) (Q : GradedEnd A (endRanks K w))
    (T : Maps K w F Q) : (∀d<0,Subsingleton (Q.group d)) ∧ Primitive (T.through (inc F) (proj F)) := by
  obtain ⟨_,neg⟩:=end_degrees K w
  have hu : unit (F.closed.trace (F.C.ident _)) := F.closed.unit_ident (gray_unit w)
  exact ⟨below_zero Q neg,UniversalProduct.primitive F.universal F.fiber F.pair T neg (grey_singleton w)
    (itinerary w) (physical_path w) (BinaryFoamDegree.movie_grade w) F.closed.trace F.closed.linear hu⟩

/-- Full integral normalized product, polynomial quotient, actual tensor
fiber divisor test, and product of two fields away from the divisor. -/
theorem order {K : Laws} (n : ℕ) (hn : 4≤n) (D : DigonLaw.Rules E)
    (F : Diagrams S E (wordFor n)) (Q : GradedEnd A (endRanks K (wordFor n))) (T : Maps K _ F Q)
    (robert : TermLaw _ (allOrientations (wordFor n)).items (fits _) (F.pair.compose (proj F) (inc F))) :
    (∀d<0,Subsingleton (Q.group d)) ∧ ∃ z : A,
      (z=T.through (inc F) (proj F) ∨ z= -T.through (inc F) (proj F)) ∧ z*z=(n:ℤ) • z ∧
      Nonempty (Standard z) ∧ (∃ e : A≃+*AdjoinRoot (relation n),e z=AdjoinRoot.root _) ∧
      (∀ (k : Type) [Field k] (p : ℕ) [CharP k p],
        (∃ e : k ⊗[ℤ] A, e*e=e ∧ e≠0 ∧ e≠1) ↔ ¬p∣n) ∧
      ∀ (k : Type) [Field k],(n:k)≠0 → Nonempty (k ⊗[ℤ] A ≃+* k×k) := by
  let w:=wordFor n
  let m:=F.pair.compose (proj F) (inc F)
  let y:=T.through (inc F) (proj F)
  have scalar:m.natAbs=n := (UniversalBinary.binary_full D n hn F robert).2.2.1
  have sq:y*y=m • y := T.stack ..
  obtain ⟨neg,primitive⟩:=unshifted F Q T
  have b:_root_.Basis (Fin 2) ℤ A := (degreeBasis Q).reindex (finCongr (end_degrees K w).1)
  obtain ⟨z,choice,Sq,P⟩ : ∃ z : A,(z=y ∨ z= -y) ∧ z*z=(n:ℤ) • z ∧ Primitive z := by
    have sign : m=(n:ℤ) ∨ m= -(n:ℤ) := by omega
    rcases sign with pos|neg
    · exact ⟨y,Or.inl rfl,sq.trans (congrArg (· • y) pos),primitive⟩
    · refine ⟨-y,Or.inr rfl,?_,?_⟩
      · rw [neg_mul_neg,sq,neg,neg_smul,smul_neg]
      · intro k x eq;apply primitive k (-x);rw [smul_neg,←eq,neg_neg]
  have size : (2:ℤ)≤n := by omega
  let B:=(standard_basis b z _ size Sq P).some
  exact ⟨neg,z,choice,Sq,⟨B⟩,quotient_order b z _ size Sq P,fun k _ p _=>base_change_divisor k p n B Sq,
    fun k _ nonzero=>⟨split_fiber k n nonzero B Sq⟩⟩

end MuThree.Application.BinaryOrder
