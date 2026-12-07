import Applications.OrdinaryForkRibbon
import Applications.OrdinaryValuations
import MuThree.OrdinaryConsecutive
import MuThree.OrdinaryRedTransfer

/-! Both forms of §3F.1 and 3F.3. The objects and negative fork positions
are indexed by the original axial ribbon. The scalar before and after
the physical fork grafts is the integer represented by the ladder.
-/
noncomputable section
namespace MuThree.Application.OrdinaryRealization
open CategoryTheory
open Ladder Ladder.Axial.Indexed OrdinaryFoamOrder RedGenerators IntegralFork
open BinaryGeometry.Pairing MixedHom OrdinaryNegativeLegs OrdinaryForkRibbon

universe v u
variable {C:Type u} [Category.{v} C] [Preadditive C]
variable {ms:List Bool} {K:OrdinaryMixed.Laws}

private def reflectedBasis {P Q:Presentation} {r:ℕ} (R:Bending P Q) (B:MixedHom.Basis P r) : MixedHom.Basis Q r where
  coord q:=B.coord (backward R q)
  vector z:=forward R (B.vector z)
  recover q:=by rw [B.recover,forward_backward]
  coordinates z:=by rw [backward_forward,B.coordinates]
  add x y j:=by
    have back:backward R (plus Q x y)=plus P (backward R x) (backward R y):=by
      apply (Function.LeftInverse.injective (backward_forward R))
      simp [forward_plus,forward_backward]
    rw [back,B.add]
  scalar a x j:=by
    have back:backward R (scale Q a x)=scale P a (backward R x):=by
      apply (Function.LeftInverse.injective (backward_forward R))
      simp [forward_scale,forward_backward]
    rw [back,B.scalar]

def signedStage (F:Foams (drawing ms) (mixed K ms)) : Stage where
  pair:=F.pair.pair
  rank:=ranks (mixed K ms) (drawing ms).arcs
  upper:=F.terminal.ordinaryBasis
  lower:=reflectedBasis F.pair.reflect F.terminal.ordinaryBasis

/-- A closed mixed picture remembers which internal trivalent centers
are on the matching bank. The tagged original gray rays identify the
still unexpanded mixed arcs; both positions of an attached double fork
are the explicitly paired physical ports. -/
structure Picture where
  Flag:Type
  mate:Flag→Flag
  rotation:Flag→Flag
  onMatching:Flag→Bool
  gray:Flag→Bool

def picture {inv:Bool} (s:Finset (Site ms inv)) : Picture where
  Flag:=Flag s
  mate:=edge s
  rotation:=cycle s
  onMatching | .original _=>false | .hub _ b _=>b
  gray | .original d=>OrdinaryConsecutive.Free d | .hub _ _ i=>decide (i≠0)

/-- Evaluation of a single integral digon in an arbitrary surrounding
axial diagram, together with the comparison of the empty graft and the
original foam movie. The input contains neither resulting pairing nor
the degree-zero rank or indices after any graft. -/
structure Interpretation (F:Foams (drawing ms) (mixed K ms)) (inv:Bool) (C:Type u) [Category.{v} C] [Preadditive C] where
  evaluate:Picture→Stage
  original:evaluate (picture (∅:Finset (Site ms inv)))=signedStage F
  attachment (s:Finset (Site ms inv)) (a:Site ms inv) (fresh:a∉s) :
    Layer (evaluate (picture s)) (evaluate (picture (insert a s))) C

variable {F:Foams (drawing ms) (mixed K ms)} {inv:Bool}
def family (X:Interpretation F inv C) : Family (Site ms inv) C where
  state s:=X.evaluate (picture s)
  add:=X.attachment

private def moveI {A B:Stage} (eq:A=B) (i:State A.pair.inclusion) : State B.pair.inclusion:=eq ▸ i
private def moveP {A B:Stage} (eq:A=B) (p:State A.pair.projection) : State B.pair.projection:=eq ▸ p

def startI (X:Interpretation F inv C) : State ((family X).state ∅).pair.inclusion :=
  moveI X.original.symm (inc _ F)
def startP (X:Interpretation F inv C) : State ((family X).state ∅).pair.projection :=
  moveP X.original.symm (proj _ F)

private theorem transport {A B:Stage} (eq:A=B) (i:State A.pair.inclusion) (p:State A.pair.projection) {n}
    (low:Lowest A) (ok:FullAt A.pair i p n) :
    Lowest B ∧ FullAt B.pair (moveI eq i) (moveP eq p) n := by subst B;exact ⟨low,ok⟩

structure Pairings (X:Interpretation F inv C) (h:ℕ) : Prop where
  signed : FullAt F.pair.pair (inc _ F) (proj _ F) h
  allPositive : ∃i p, Extended (family X) (startI X) (startP X) Finset.univ i p ∧
    FullAt (X.evaluate (picture (Finset.univ:Finset (Site ms inv)))).pair i p h
  tripods : Fintype.card (Site ms inv)=3*(ms.length+1)+3
  legs : ∀first:Site ms inv→Bool,(OrdinaryForkSites.boundary (roster ms inv) first).length=9*(ms.length+1)+9
  consecutive (a:Site ms inv) : OrdinaryConsecutive.NextBoundary a.val ∨ OrdinaryConsecutive.NextBoundary (OrdinaryMixed.partner a.val)

theorem both (X:Interpretation F inv C) (R:terms (ms:=ms) (F.pair.compose (proj _ F) (inc _ F))) :
    Pairings X (lambda ms) := by
  have ordinary:=full_pairing F R
  have init:=transport X.original.symm (inc _ F) (proj _ F) (show Lowest (signedStage F) from mixed_ranks K ms) ordinary
  obtain ⟨_,i,p,movie,full⟩:=all_forks (family X) init.1 init.2 Finset.univ
  exact ⟨ordinary,⟨i,p,movie,full⟩,cardinal _ _,tripod_boundary _ _,
    fun a=>OrdinaryConsecutive.actual_successors a.val ((selected_iff ms inv a.val).mp a.property).1⟩

/-- A single interpretation for all diagrams. Robert's resolution is
termwise and runs over all directions on all original red bonds. -/
structure Inputs (K:OrdinaryMixed.Laws) (C:Type u) [Category.{v} C] [Preadditive C] where
  foams (ms:List Bool):Foams (drawing ms) (mixed K ms)
  resolution (ms:List Bool):terms (ms:=ms) ((foams ms).pair.compose (proj _ (foams ms)) (inc _ (foams ms)))
  forks (ms:List Bool) (rev:Bool):Interpretation (foams ms) rev C

variable (I:Inputs K C)
def Realizes (ms:List Bool) (h:ℕ) := ∀inv,Pairings (I.forks ms inv) h

theorem realize (M:Marks) : Realizes I (marks M) (scalar M) := by
  intro inv;rw [←(transfer M).1];exact both (I.forks _ _) (I.resolution _)

theorem all_entries (h:ℕ) (hh:2≤h) : ∃ms:List Bool,Realizes I ms h ∧ ms.length+1=h-1 := by
  obtain ⟨M,sc,sz⟩:=all_top_realizes h hh
  exact ⟨marks M,sc ▸ realize I M,(transfer M).2.trans sz⟩

theorem size_from_digits (abh:ABHDigits) : ∃c H:ℕ,∀h≥H,2≤h → ∃ms:List Bool,Realizes I ms h ∧
    ms.length+1≤c*(h.log2+1)*((h.log2+1).log2+1) := by
  obtain ⟨c,H,find⟩:=short_from_ABH abh
  refine ⟨c,H,fun h lo pos=>?_⟩
  obtain ⟨M,sc,sz⟩:=find h lo pos
  exact ⟨marks M,sc ▸ realize I M,(transfer M).2 ▸ sz⟩

theorem size_for_bounded (S:ℕ→Prop) (b:ℕ)
    (digits:∀p,S p → ∃ds,positiveDigits ds ∧ (fraction ds).1=p ∧ ∀d∈ds,d≤b) :
    ∀p,2≤p → S p → ∃ms:List Bool,Realizes I ms p ∧ ms.length+1≤b*(2*p.log2+1) := by
  intro p prime member;obtain ⟨M,sc,sz⟩:=short_from_bounded S b digits p prime member
  exact ⟨marks M,sc ▸ realize I M,(transfer M).2 ▸ sz⟩

theorem prescribed_valuations (expand:PositiveExpansion.SelbergExpansion) :
    ∃c:ℕ,∀h≥2,∃ms:List Bool,ms.length+1≤c*(h.log2+1) ∧ Realizes I ms (lambda ms) ∧
      ∀p:ℕ,p.Prime → p∣h → (lambda ms).factorization p=h.factorization p := by
  obtain ⟨c,find⟩:=PositiveExpansion.prescribed_valuations expand
  refine ⟨c,fun h pos=>?_⟩
  obtain ⟨ds,sz,val⟩:=find h pos
  let M:=Marks.ladder true ds false
  have sc:=transfer M
  exact ⟨marks M,sc.2 ▸ sz,sc.1 ▸ realize I M,fun p pp div=>sc.1 ▸ val p pp div⟩

end MuThree.Application.OrdinaryRealization
