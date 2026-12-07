import Applications.FlagPhysicalBoundary
import Applications.OrderSplitting
import Applications.UniversalProduct

/-! The degree-zero endomorphism ring of a crossingless matching in any
field. In the literal double, a dart records a boundary point and which
copy contains the departing arc. The edge joins the two ends of that
arc; the bivalent rotation changes copy at the common boundary point. -/
noncomputable section
namespace MuThree.Application.FlagMatchingScalars
open CategoryTheory Idempotents WebMu WebMu.Laurent Prisms UniversalProduct
open scoped TensorProduct

structure Arcs (r : ℕ) (P : Type) where
  mate : P → P
  ends : P ≃ Fin r × Bool
  paired (p : P) : ends (mate p)=((ends p).1,!(ends p).2)

open MuThree.SmallWebs FlagPhysicalBoundary

private def pairAt (W : SmallWebs.Web) (start j : ℕ) :=
  ((smallPairs W start)[j]?).getD (0,0)

private def toPair (W : SmallWebs.Web) (start r : ℕ) (hr : 0<r) (p : Fin W.b) : Fin r × Bool :=
  let j := (smallPairs W start).findIdx (fun t=>t.1=p.val || t.2=p.val)
  (⟨j%r,Nat.mod_lt _ hr⟩,decide (p.val=(pairAt W start j).2))

private def fromPair (W : SmallWebs.Web) (start r : ℕ) (hb : 0<W.b) (z : Fin r × Bool) : Fin W.b :=
  let t:=pairAt W start z.1.val
  ⟨(if z.2 then t.2 else t.1)%W.b,Nat.mod_lt _ hb⟩

private def smallMate (W : SmallWebs.Web) (hb : 0<W.b) (p : Fin W.b) : Fin W.b :=
  ⟨(SmallWebs.matching W p.val)%W.b,Nat.mod_lt _ hb⟩

private structure SmallCertificate (W : SmallWebs.Web) (start r : ℕ) (hr : 0<r) (hb : 0<W.b) : Prop where
  raw (p : Fin W.b) : (smallMate W hb p).val=SmallWebs.matching W p.val
  undo (p : Fin W.b) : fromPair W start r hb (toPair W start r hr p)=p
  redo (t : Fin r × Bool) : toPair W start r hr (fromPair W start r hb t)=t
  pair (p : Fin W.b) : toPair W start r hr (smallMate W hb p)=
    ((toPair W start r hr p).1,!(toPair W start r hr p).2)

private def smallArcs {W start r hr hb} (cert : SmallCertificate W start r hr hb) : Arcs r (Fin W.b) where
  mate:=smallMate W hb
  ends:=⟨toPair W start r hr,fromPair W start r hb,cert.undo,cert.redo⟩
  paired:=cert.pair

set_option maxRecDepth 15000 in
private theorem flowerCert : SmallCertificate flower 0 6 (by decide) (by decide) := by
  constructor <;> native_decide
set_option maxRecDepth 15000 in
private theorem thetaCert : SmallCertificate theta 5 9 (by decide) (by decide) := by
  constructor <;> native_decide

def flowerArcs := smallArcs flowerCert
def thetaArcs := smallArcs thetaCert

theorem small_physical :
    (∀p,(flowerArcs.mate p).val=SmallWebs.matching flower p.val) ∧
    (∀p,(thetaArcs.mate p).val=SmallWebs.matching theta p.val) := ⟨flowerCert.raw,thetaCert.raw⟩

open BinaryRail BinaryGeometry BinaryGeometry.Cells BinaryGeometry.Matching
open BinaryGeometry.WebFaces BinaryGeometry.FoamSites

private def endSide : Matching.End ≃ Bool where
  toFun | .left => false | .right => true
  invFun | false => .left | true => .right
  left_inv e:=by cases e <;> rfl
  right_inv b:=by cases b <;> rfl

/-- Each entry of the actual binary marked-corner roster contributes its
two surviving gray legs. The partner here is the edge produced by erasing
the selected boundaries in `Matching.forced_reduced_matching`. -/
def binaryArcs (w : List Move) : Arcs (markedRoster w).items.length (Leg (ofWord w)) := by
  classical
  let S:=markedRoster w
  let e:=List.Nodup.getEquivOfForallMemList S.items S.distinct S.full
  refine ⟨Matching.matching,e.symm.prodCongr endSide,?_⟩
  rintro ⟨c,s⟩
  cases s <;> rfl

abbrev Physical := (r : ℕ) × (P : Type) × Arcs r P

def physical (n : ℕ) : Physical :=
  if n=2 then ⟨6,_,flowerArcs⟩ else if n=3 then ⟨9,_,thetaArcs⟩ else ⟨_,_,binaryArcs (wordFor n)⟩

theorem aligned_size (n : ℕ) : (physical n).1=(signs n).length := by
  unfold physical signs
  split_ifs with hf ht
  · native_decide
  · native_decide
  · simp only [binarySigns,List.length_map]
    exact (marked_perm _ _).length_eq.symm


variable {r : ℕ} {P : Type}

def edge (A : Arcs r P) (d : P × Bool) := (A.mate d.1,d.2)
def turn (d : P × Bool) := (d.1,!d.2)

abbrev Circle := Bool × Bool

def arcEdge {I : Type} (d : I × Circle) := (d.1,!d.2.1,d.2.2)
def arcTurn {I : Type} (d : I × Circle) := (d.1,d.2.1,!d.2.2)

def chart (A : Arcs r P) : P × Bool ≃ Fin r × Circle :=
  (A.ends.prodCongr (Equiv.refl Bool)).trans (Equiv.prodAssoc _ _ _)

theorem literal_double (A : Arcs r P) (d : P × Bool) :
    chart A (edge A d)=arcEdge (chart A d) ∧ chart A (turn d)=arcTurn (chart A d) := by
  obtain ⟨p,s⟩:=d
  change (((A.ends (A.mate p)).1,(A.ends (A.mate p)).2,s)=((A.ends p).1,!(A.ends p).2,s)) ∧ _
  exact ⟨by rw [A.paired],rfl⟩

inductive Reach (A : Arcs r P) : P × Bool → P × Bool → Prop
  | refl (x) : Reach A x x
  | edge {x y} : Reach A x y → Reach A x (FlagMatchingScalars.edge A y)
  | seam {x y} : Reach A x y → Reach A x (turn y)

private theorem flip_of_ne {a b : Bool} (h : a≠b) : (!a)=b := by cases a <;> cases b <;> simp_all

/-- The components of the physical matching double are indexed exactly
by the arcs; either copy and either end belongs to that same circle. -/
theorem component (A : Arcs r P) (x y : P × Bool) :
    Reach A x y ↔ (chart A x).1=(chart A y).1 := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | edge h ih => rw [(literal_double _ _).1];exact ih
    | seam h ih => rw [(literal_double _ _).2];exact ih
  · intro same
    by_cases sameEnd : (chart A x).2.1=(chart A y).2.1
    · by_cases sheet : (chart A x).2.2=(chart A y).2.2
      · have eq:= (chart A).injective (Prod.ext same (Prod.ext sameEnd sheet))
        exact eq ▸ Reach.refl x
      · have sq : (!(chart A x).2.2)=(chart A y).2.2 := flip_of_ne sheet
        have eq:turn x=y := (chart A).injective (by rw [(literal_double _ _).2];exact Prod.ext same (Prod.ext sameEnd sq))
        exact eq ▸ Reach.seam (.refl x)
    · have other : (!(chart A x).2.1)=(chart A y).2.1 := flip_of_ne sameEnd
      by_cases sheet : (chart A x).2.2=(chart A y).2.2
      · have eq:edge A x=y := (chart A).injective (by rw [(literal_double _ _).1];exact Prod.ext same (Prod.ext other sheet))
        exact eq ▸ Reach.edge (.refl x)
      · have sq : (!(chart A x).2.2)=(chart A y).2.2 := flip_of_ne sheet
        have eq:turn (edge A x)=y := (chart A).injective (by
          rw [(literal_double _ _).2,(literal_double _ _).1];exact Prod.ext same (Prod.ext other sq))
        exact eq ▸ Reach.seam (.edge (.refl x))

/-- Kuperberg's vacuum, circle-removal, and relabelling laws on closed
dart diagrams. The added `none` component has the two bivalent
vertices of one circle in the same dart convention as the double. -/
structure CircleLaw where
  value {D : Type} : (D → D) → (D → D) → Laurent
  relabel {D E : Type} {p q : D → D} {p' q' : E → E} (f : D ≃ E)
    (edgeMap : ∀x,f (p x)=p' (f x)) (turnMap : ∀x,f (q x)=q' (f x)) : value p q=value p' q'
  vacuum : value (@arcEdge (Fin 0)) (@arcTurn (Fin 0))=one
  circle (I : Type) : value (@arcEdge (Option I)) (@arcTurn (Option I))=
    mul three (value (@arcEdge I) (@arcTurn I))

theorem power (L : CircleLaw) (r : ℕ) :
    L.value (@arcEdge (Fin r)) (@arcTurn (Fin r))=pow three r := by
  induction r with
  | zero => exact L.vacuum
  | succ r ih =>
    let e:Fin (r+1) × Circle ≃ Option (Fin r) × Circle := (finSuccEquiv r).prodCongr (Equiv.refl Circle)
    rw [L.relabel e (p':=arcEdge) (q':=arcTurn) (fun _=>rfl) (fun _=>rfl),L.circle,ih]
    rfl

theorem bracket (L : CircleLaw) (A : Arcs r P) :
    L.value (edge A) turn=pow three r :=
  (L.relabel (chart A) (fun d=>(literal_double A d).1) (fun d=>(literal_double A d).2)).trans (power L r)

theorem top_power (r : ℕ) : Monic (pow three r) (2*(r:ℤ)) := by
  induction r with
  | zero => simp [pow,one,monomial,Monic,Bounded,coeff]
  | succ r ih =>
    simpa [pow,Int.mul_add,Int.add_comm] using monic_mul three_top ih

def rank (L : CircleLaw) (A : Arcs r P) (d : ℤ) :=
  (coeff (L.value (edge A) turn) (2*(r:ℤ)-d)).toNat

theorem graded_rank (L : CircleLaw) (A : Arcs r P) :
    rank L A 0=1 ∧ ∀d<0,rank L A d=0 := by
  unfold rank
  rw [bracket,sub_zero,(top_power r).2]
  exact ⟨rfl,fun d hd=>by rw [Prisms.zero_above _ (top_power r).1 (by omega)];rfl⟩

variable {K C : Type} [Field K] [Category.{0} C] [Preadditive C] [Linear K C]

/-- The turning and closed-web graded-freeness theorem and homogeneous
base change identify the integral groups, the actual graded field groups
and the unshifted endomorphisms of the represented matching. -/
structure Fiber (L : CircleLaw) (A : Arcs r P) (K : Type) [Field K] {C : Type} [Category.{0} C]
    [Preadditive C] [Linear K C] (R : C) where
  integralEnd : Type
  [ringEnd : Ring integralEnd]
  graded : GradedEnd integralEnd (rank L A)
  fieldGroup (d : ℤ) : Type
  [abelian (d : ℤ) : AddCommGroup (fieldGroup d)]
  [linear (d : ℤ) : Module K (fieldGroup d)]
  extend (d : ℤ) : letI:=graded.groupLaw d; K ⊗[ℤ] graded.group d ≃ₗ[K] fieldGroup d
  degreeZero : fieldGroup 0 ≃ₗ[K] End R
attribute [instance] Fiber.ringEnd Fiber.abelian Fiber.linear

variable {L : CircleLaw} {A : Arcs r P} {R : C} (F : Fiber L A K R)

def fieldBasis (d : ℤ) : Basis (Fin (rank L A d)) K (F.fieldGroup d) := by
  letI:=F.graded.groupLaw d
  exact ((F.graded.basis d).baseChange K).map (F.extend d)

theorem negative (d : ℤ) (hd : d<0) : Subsingleton (F.fieldGroup d) := by
  refine ⟨fun x y=>(fieldBasis F d).equivFun.injective (funext fun i=>?_ )⟩
  have := (graded_rank L A).2 d hd
  have := i.isLt
  omega

def endBasis : Basis (Fin (rank L A 0)) K (End R) := (fieldBasis F 0).map F.degreeZero

include F in
theorem dimension : Module.finrank K (End R)=1 := by
  simpa [(graded_rank L A).1] using Module.finrank_eq_card_basis (endBasis F)

private def ordinaryRing : K ≃+* End R := by
  letI:=Module.Finite.of_basis (endBasis F)
  let e : K ≃ₗ[K] End R:=LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_self,dimension F])
  exact RingEquiv.ofBijective (algebraMap K (End R)) (bijective_algebraMap_of_linearEquiv e)

/-- The inverse is the canonical scalar action on the identity cylinder. -/
def ring : End ((toKaroubi C).obj R) ≃+* K := (OrderCategory.karEnd R).trans (ordinaryRing F).symm

theorem cylinder (a : K) : ((ring F).symm a).f=a • 𝟙 R := by
  change algebraMap K (End R) a=a • 𝟙 R
  exact Algebra.algebraMap_eq_smul_one a

end MuThree.Application.FlagMatchingScalars
