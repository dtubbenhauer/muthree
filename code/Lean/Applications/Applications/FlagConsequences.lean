import Applications.FlagMain
import Applications.JamesComparison
import Applications.LayeredMain

/-! Downstream conclusions of 1D.1 and 4G.1--2 at the same aligned flags
as 1C.1. In particular the prime, degree, partitions and flag dimension
use the literal specialization of the ordinary-basis Laurent coordinate. -/
noncomputable section
namespace MuThree.Application.FlagConsequences
open FlagOriginal FlagKwon James PermutationRank Layered MuThree.Flags MuThree.FlagLabels

variable {H : ∀D,James.Coordinates D} {n p : ℕ}

theorem at_divisor (R : Schensted) (P : AlignedCut n H) (hn : 2≤n)
    (prime : p.Prime) (dvd : p∣n) : 0<(H P.D).change p (triples P.D) P.X.upper.w := by
  obtain ⟨low,_,_,_,poly,_⟩:=main R P hn
  rw [←low,(P.full.coordinates p prime).evaluate]
  have h:=specialized _ (poly p prime)
  rw [h,if_pos dvd];decide

theorem rank (P : AlignedCut n H) : 3≤P.D := by
  have count:=(boundary_size P.boundary).1
  have size:=P.size.trans (normalized_dimension P.signs)
  omega

theorem james (R : Schensted) (P : AlignedCut n H) (hn : 2≤n) (prime : p.Prime) (dvd : p∣n)
    (L : CharacterComparison P.D (H P.D)) (S : SchurComparison P.D (H P.D)) :
    (P.D<p → ∃wt χ,InRange p wt ∧ (L.simple p wt χ : ℤ)≠L.predicted p wt χ) ∧
    (triangle P.D<p → ∃η ξ : YoungDiagram,η.card=p*triangle P.D ∧ ξ.card=p*triangle P.D ∧
      Principal p (triangle P.D) η ∧ Principal p (triangle P.D) ξ ∧
      (∀j,ξ.rowLen j-ξ.rowLen (j+1)<p) ∧ S.rootOfUnity p (p*triangle P.D) η ξ <
      S.symmetricGroup p (p*triangle P.D) η ξ) := by
  obtain ⟨low,lt,_,_,_,_⟩:=main R P hn
  have diff : triples P.D≠P.X.upper.w:=low ▸ lt.2
  have extra:=at_divisor R P hn prime dvd
  refine ⟨fun d=>lusztig_counterexample L prime d diff extra,?_⟩
  intro small
  have many:=rank P
  have mul:=Nat.mul_le_mul_left P.D (show 2≤P.D-1 by omega)
  have bound:P.D<p:=by unfold triangle at small; omega
  refine ⟨partition prime.pos bound.le (triples P.D),partition prime.pos bound.le P.X.upper.w,
    partition_card ..,partition_card ..,(principal_partition ..).1,(principal_partition ..).1,
    partition_restricted bound P.X.upper.w,?_⟩
  rw [S.ordinary_entry prime bound,S.modular_entry prime bound]
  exact strict_standard _ diff extra

theorem large_prime (R : Schensted) (P : AlignedCut p H) (prime : p.Prime) (large : 2^14≤p)
    (L : CharacterComparison P.D (H P.D)) (S : SchurComparison P.D (H P.D)) :
    (∃wt χ,InRange p wt ∧ (L.simple p wt χ : ℤ)≠L.predicted p wt χ) ∧
    ∃η ξ : YoungDiagram,η.card=p*triangle P.D ∧ ξ.card=p*triangle P.D ∧
      Principal p (triangle P.D) η ∧ Principal p (triangle P.D) ξ ∧
      (∀j,ξ.rowLen j-ξ.rowLen (j+1)<p) ∧ triangle P.D<p ∧
      S.rootOfUnity p (p*triangle P.D) η ξ<S.symmetricGroup p (p*triangle P.D) η ξ := by
  obtain ⟨low,lt,_,_,_,_⟩:=main R P prime.two_le
  have diff : triples P.D≠P.X.upper.w:=low ▸ lt.2
  exact both_bounds S L prime diff (at_divisor R P prime.two_le prime (dvd_refl p)) large
    (P.size ▸ (boundary_size P.boundary).2.2.2 (by omega))

variable (R : Schensted) (cut : ∀n,2≤n → AlignedCut n H) (I : ∀D,ICData D) (S : SliceLaws I)
    (ar : AcharRiche I H) (k : ℕ) (hk : 8≤k)

def strata := allStrata H (fun n hn=>layered R (cut n hn) hn) k hk

include S ar in
theorem common : ∀n,2≤n → n≤2^(k/4)+1 →
    Strict (strata R cut k hk n) (Layered.layered k) ∧ ∀p,p.Prime →
    (I (3*k)).decomposition p (strata R cut k hk n) (Layered.layered k)=if p∣n then 1 else 0 :=
  common_family I S H ar (fun n hn=>FlagOriginal.layered R (cut n hn) hn) k hk

include R cut S ar hk in
theorem components {Component : Type} [DecidableEq Component]
    (C : Cycles (PermutationRank.Perm (3*k)) Component (fun p t=>(I (3*k)).decomposition p t (Layered.layered k))) :
    (∀p,p.Prime → p≤2^(k/4)+1 → ∃P : Finset (PermutationRank.Perm (3*k)),(2^(k/4)+1)/p≤10*P.card ∧
      ∀x∈P,(I (3*k)).decomposition p x (Layered.layered k)=1) ∧
    ∃P : Finset Component,(2:ℝ)^((k:ℝ)/4)≤40*P.card ∧ ∀t∈P,0<C.multiplicity t :=
  common_components I S H ar (fun n hn=>FlagOriginal.layered R (cut n hn) hn) k hk C

end MuThree.Application.FlagConsequences
