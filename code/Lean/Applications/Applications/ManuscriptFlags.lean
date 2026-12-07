import Applications.FlagDrawingInterpretation

/-! Paper-facing results on the same actual integer family and the same
ordinary Schubert variety at every prime. The physical flag size, both
permutations and the supports of the integral sheaves precede the prime.
No integer-indexed flag realization is an input to these results. -/
noncomputable section
namespace MuThree.Application.ManuscriptFlags
open PermutationRank FlagPhysicalFamily FlagPhysicalOrder FlagWeightTheory FlagDrawingInterpretation
open MuThree.FlagLabels MuThree.Flags
open FlagKwon FlagMultiplicity FlagOriginal James Layered

variable {S : SchubertTheory} {L : Literature S} {F : Realization} (B : Charts F L)

def chosen (n : ℕ) (hn : 2≤n) := FlagDrawingInterpretation.cut B n hn

include B in
/-- Theorem 1C.1. The KL coefficient is a Laurent polynomial; the
last group is a stalk or costalk of the ordinary integral IC complex. -/
theorem flags (n : ℕ) (hn : 2≤n) :
    ∃D,∃x w : PermutationRank.Perm D,x=Layered.triples D ∧ Strict x w ∧
      LongestDecreasingBound (FlagLongest.word x) 3 ∧ LongestDecreasingBound (FlagLongest.word w) 3 ∧
      (n=2 → D=9) ∧ (n=3 → D=13) ∧ (4≤n → D≤12*((n-2).log2+1)-2) ∧
      (∀p,p.Prime → S.KL D p x w=if p∣n then one else 0) ∧
      ∀p,p.Prime → p∣n → ∃y s k, FlagICTorsion.torsion p (S.IC D w y s k) :=
  by
  let P:=chosen B n hn
  obtain ⟨lo,lt,x,w,poly,torsion⟩:=FlagOriginal.main L.RS P hn
  obtain ⟨_,two,three,big⟩:=boundary_size P.boundary
  exact ⟨P.D,P.X.lower.w,P.X.upper.w,lo,lt,x,w,fun h=>P.size.trans (two h),fun h=>P.size.trans (three h),
    fun h=>P.size ▸ big h,poly,torsion⟩

/-- The two assertions of 1D.1 at the actual flag size of 1C.1. -/
theorem james {n p : ℕ} (hn : 2≤n) (prime : p.Prime) (dvd : p∣n)
    (C : CharacterComparison (chosen B n hn).D (S.H _)) (H : SchurComparison (chosen B n hn).D (S.H _)) :
    let D:=(chosen B n hn).D
    (D<p → ∃wt χ,InRange p wt ∧ (C.simple p wt χ : ℤ)≠C.predicted p wt χ) ∧
    (triangle D<p → ∃η ξ : YoungDiagram,η.card=p*triangle D ∧ ξ.card=p*triangle D ∧
      Principal p (triangle D) η ∧ Principal p (triangle D) ξ ∧
      (∀j,ξ.rowLen j-ξ.rowLen (j+1)<p) ∧ H.rootOfUnity p (p*triangle D) η ξ <
      H.symmetricGroup p (p*triangle D) η ξ) :=
  FlagConsequences.james L.RS (chosen B n hn) hn prime dvd C H

theorem large_prime {p : ℕ} (prime : p.Prime) (large : 2^14≤p)
    (C : CharacterComparison (chosen B p prime.two_le).D (S.H _))
    (H : SchurComparison (chosen B p prime.two_le).D (S.H _)) :
    let D:=(chosen B p prime.two_le).D
    (∃wt χ,InRange p wt ∧ (C.simple p wt χ : ℤ)≠C.predicted p wt χ) ∧
    ∃η ξ : YoungDiagram,η.card=p*triangle D ∧ ξ.card=p*triangle D ∧
      Principal p (triangle D) η ∧ Principal p (triangle D) ξ ∧
      (∀j,ξ.rowLen j-ξ.rowLen (j+1)<p) ∧ triangle D<p ∧
      H.rootOfUnity p (p*triangle D) η ξ<H.symmetricGroup p (p*triangle D) η ξ :=
  FlagConsequences.large_prime L.RS (chosen B p prime.two_le) prime large C H

variable (I : ∀D,ICData D) (U : SliceLaws I) (ar : AcharRiche I S.H) (k : ℕ) (hk : 8≤k)

def stratum (n : ℕ) := FlagConsequences.strata L.RS (chosen B) k hk n

include U ar in
/-- Lemma 4G.1 at a single upper permutation for the whole family. -/
theorem common (n : ℕ) (hn : 2≤n) (fits : n≤2^(k/4)+1) :
    Strict (stratum B k hk n) (Layered.layered k) ∧ ∀p,p.Prime →
      (I (3*k)).decomposition p (stratum B k hk n) (Layered.layered k)=if p∣n then 1 else 0 :=
  FlagConsequences.common L.RS (chosen B) I U ar k hk n hn fits

include B U ar hk in
/-- Lemma 4G.2, with multiplicity-one strata counted separately at each
prime and at least 2^(k/4)/40 actual characteristic-cycle components. -/
theorem components {Component : Type} [DecidableEq Component]
    (C : Cycles (PermutationRank.Perm (3*k)) Component (fun p t=>(I (3*k)).decomposition p t (Layered.layered k))) :
    (∀p,p.Prime → p≤2^(k/4)+1 → ∃P : Finset (PermutationRank.Perm (3*k)),(2^(k/4)+1)/p≤10*P.card ∧
      ∀x∈P,(I (3*k)).decomposition p x (Layered.layered k)=1) ∧
    ∃P : Finset Component,(2:ℝ)^((k:ℝ)/4)≤40*P.card ∧ ∀t∈P,0<C.multiplicity t :=
  FlagConsequences.components L.RS (chosen B) I U ar k hk C

end MuThree.Application.ManuscriptFlags
