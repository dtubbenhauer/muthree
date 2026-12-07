import Applications.FlagWeightTheory
import Applications.FlagConsequences

/-! Construction for every n. The input catalogues interpret named drawings,
their coefficient extensions, and arbitrary rectangular weights. The proof
selects the actual pair, reads its exterior, computes its two permutations
and evaluates that single pair in every residue field. -/
noncomputable section
namespace MuThree.Application.FlagPhysicalFamily
open CategoryTheory Limits Idempotents FlagPhysicalOrder FlagOriginal FlagKwon FlagPhysicalCut
open FlagWeightTheory FlagTableSize FlagMultiplicity FlagOrderMultiplicity
open MuThree.FlagLabels PermutationRank
noncomputable local instance labelDec {r : ℕ} {ν : List ℕ} : DecidableEq (Label r ν) := Classical.decEq _

/-- Region and sector coordinates for Russell's boundary reading at a cut. -/
structure DualDrawing where
  Faces : Type
  adjacent : SimpleGraph Faces
  sector : ℕ→Faces

def DualDrawing.distance (D : DualDrawing) (j : ℕ) := D.adjacent.dist (D.sector 0) (D.sector j)

def cups (r : ℕ) : DualDrawing :=
  ⟨_,FlagMatchingTable.dual r,FlagMatchingTable.region r⟩

theorem cups_dist (r : ℕ) : (cups r).distance=FlagMatchingTable.depth r := by
  funext j
  unfold DualDrawing.distance cups FlagMatchingTable.depth
  have initial : FlagMatchingTable.region r 0=none:=by simp [FlagMatchingTable.region]
  simp only [initial]

/-- The generic signed web basis at an aligned tuple of arc pairs. Its
distinguished empty entry is the adjacent-arc diagram. Every other
nonelliptic web has a region graph with a specified boundary reading.
The two representation-theoretic laws are uniform in the diagram. -/
structure Crystal (bs : List Bool) where
  C : Type
  [cat : Category.{0} C]
  [add : Preadditive C]
  [bip : HasFiniteBiproducts C]
  [lin : Linear ℚ C]
  Other : Type
  object : Option Other→C
  dual : Other→DualDrawing
  name : Option Other → Label bs.length (weights bs)
  injective : Function.Injective name
  char : Ordinary (Label bs.length (weights bs)) C
  own (v) : 0<char.char ((toKaroubi C).obj (object v)) (name v) 0
  russell (v) : (name v).val.cols=
    FlagMatchingTable.tableau bs.length (FlagMatchingTable.negative bs)
      ((v.elim (cups bs.length) dual).distance)
attribute [instance] Crystal.cat Crystal.add Crystal.bip Crystal.lin

def Crystal.canonical {bs : List Bool} (Q : Crystal bs) : Canonical Q.C (Label bs.length (weights bs)) :=
  ⟨_,fun v=>(toKaroubi _).obj (Q.object v),Q.name,Q.injective,Q.char,Q.own⟩

theorem Crystal.matching_table {bs : List Bool} (Q : Crystal bs) :
    (Q.name none).val.cols=signedColumns bs.length (signAt bs) := by
  rw [Q.russell none]
  change FlagMatchingTable.tableau _ _ (cups _).distance=_
  rw [cups_dist,FlagMatchingTable.signed]

/-- The rational base change of the underlying physical integral webs.
All composition identities concern arbitrary morphisms, and identify the
endomorphism ring with the tensor extension of the integral physical ring. -/
structure Interpreted {bs : List Bool} (Q : Crystal bs) {n : ℕ} (B : Pair n) where
  drawing : Option Q.Other
  maps : FoamOrderClassification.Fiber (K:=ℚ) B.hom B.through (Q.object drawing) (Q.object none)

def Interpreted.model {bs : List Bool} {Q : Crystal bs} {n : ℕ} {B : Pair n} (I : Interpreted Q B) :
    Generic B bs.length (weights bs) where
  slots:=(total_weights bs).1
  fibre:=⟨Q.C,Q.object I.drawing,Q.object none,I.maps⟩
  basis:=Q.canonical
  R:=none
  W:=I.drawing
  matching:=Iso.refl _
  web:=Iso.refl _

structure SignedContent (r : ℕ) (ν : List ℕ) : Prop where
  slots : ν.length=2*r
  total : ν.sum=3*r
  entries : ∀j∈ν,j=1 ∨ j=2

theorem signed_content (bs : List Bool) : SignedContent bs.length (weights bs) := by
  refine ⟨(total_weights bs).1,(total_weights bs).2,?_⟩
  intro j h
  obtain ⟨b,_,hb⟩:=List.mem_flatMap.mp h
  cases b <;> simp_all [pairWeights,or_comm]

/-- Fixed mathematical theories and conventions. The Kwon/graded-KLR
and sheaf comparison is on every tableau of every weight, with no n,
matching or choice of upper label among its parameters. -/
structure Literature (S : SchubertTheory) where
  RS : Schensted
  native {r : ℕ} {ν : List ℕ} (u : Label r ν) : Native u.val
  allWeights (r : ℕ) (ν : List ℕ) (valid : SignedContent r ν) (p : ℕ) (hp : p.Prime) :
    letI : Fact p.Prime:=⟨hp⟩
    Weight S r ν p native

/-- Restrict the general spider and foam interpretations to the physical
flower, theta and binary ribbon diagrams. The remaining data specify
the object and Hom maps for their rational and modular scalar extensions.
They contain no permutation, matrix entry, shift comparison, or positive
characteristic indecomposability hypothesis. -/
structure Models (F : Realization) {S : SchubertTheory} (L : Literature S) where
  crystal (bs : List Bool) : Crystal bs
  rational (n : ℕ) (hn : 2≤n) : Interpreted (crystal (normalize (FlagPhysicalBoundary.signs n))) (physical F n hn)
  modular (n : ℕ) (hn : 2≤n) (p : ℕ) (hp : p.Prime) :
    letI : Fact p.Prime:=⟨hp⟩
    let G:=(rational n hn).model
    Fibre G (L.allWeights _ _ (signed_content _) p hp)

variable {S : SchubertTheory} (L : Literature S) (F : Realization) (M : Models F L)

def assemble {n : ℕ} (hn : 2≤n) (bs : List Bool) (boundary : Boundary bs n)
    (Q : Crystal (normalize bs)) {B : Pair n} (T : Interpreted Q B)
    (residue : ∀p,∀hp : Nat.Prime p, letI : Fact p.Prime:=⟨hp⟩
      Fibre T.model (L.allWeights _ _ (signed_content _) p hp)) : AlignedCut n S.H := by
  let b:=normalize bs
  let G:=T.model
  let X:=fixed G L.native
  let D:=flagSize b.length (weights b)
  have nz : n≠0:=by omega
  let Comp (p : ℕ) (hp : p.Prime) : letI : Fact p.Prime:=⟨hp⟩
      FieldGeometry G L.native nz p (S.H D) (S.IC D) := by
      letI : Fact p.Prime:=⟨hp⟩
      exact realization G nz (L.allWeights _ _ (signed_content _) p hp) (residue p hp)
  let full : Schubert D (S.H D) :=
    { IC:=S.IC D, coordinates:=fun p hp=>by letI : Fact p.Prime:=⟨hp⟩; exact coordinates G L.native (Comp p hp)
      support:=fun p hp=>by letI : Fact p.Prime:=⟨hp⟩; exact (Comp p hp).support
      parity:=fun p hp=>by letI : Fact p.Prime:=⟨hp⟩; exact (Comp p hp).ICparity }
  exact {
    signs:=bs
    boundary:=boundary
    D:=D
    size:=rfl
    X:=X
    lowerFlow:=Q.matching_table
    labels:=Label b.length (weights b)
    V:=V G nz
    full:=full
    comparison:=fun p hp=>by letI : Fact p.Prime:=⟨hp⟩; exact atPrime G L.native L.RS (Comp p hp)}

def cut (n : ℕ) (hn : 2≤n) : AlignedCut n S.H :=
  assemble L hn _ (FlagPhysicalBoundary.aligned n hn) _ (M.rational n hn) (M.modular n hn)

include L F M in
/-- Theorem 1C.1 in the fixed Schubert theory S. Both permutations and
the IC object precede the prime quantifier. -/
theorem flags (n : ℕ) (hn : 2≤n) :
    ∃D,∃x w : Perm D, x=Layered.triples D ∧ Strict x w ∧
      LongestDecreasingBound (FlagLongest.word x) 3 ∧ LongestDecreasingBound (FlagLongest.word w) 3 ∧
      (n=2 → D=9) ∧ (n=3 → D=13) ∧ (4≤n → D≤12*((n-2).log2+1)-2) ∧
      (∀p,p.Prime → S.KL D p x w=if p∣n then one else 0) ∧
      ∀p,p.Prime → p∣n → ∃y s k, FlagICTorsion.torsion p (S.IC D w y s k) := by
  let P:=cut L F M n hn
  obtain ⟨lo,lt,x,w,poly,torsion⟩:=FlagOriginal.main L.RS P hn
  obtain ⟨_,two,three,big⟩:=boundary_size P.boundary
  exact ⟨P.D,P.X.lower.w,P.X.upper.w,lo,lt,x,w,fun h=>P.size.trans (two h),fun h=>P.size.trans (three h),
    fun h=>P.size ▸ big h,poly,torsion⟩

end MuThree.Application.FlagPhysicalFamily
