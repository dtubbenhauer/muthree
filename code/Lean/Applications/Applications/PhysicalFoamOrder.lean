import Applications.FoamOrderClassification
import Applications.BinaryOrder
import Applications.RedGenerators
import MuThree.SmallPigments

/-! Lemma 3G.3 at every integer, including the literal 12- and 18-leg
flower/theta. The scalar, universal lift, actual integral order and the
matching summand are retained together. -/
noncomputable section
namespace MuThree.Application.PhysicalFoamOrder
open FoamOrderClassification RedGenerators RedPigmentMovie UniversalFoam UniversalProduct Orders
open BinaryGeometry BinaryGeometry.IntegerPairings BinaryGeometry.Robert MuThree.MixedHom
open MuThree.SmallWebs.PigmentGeometry MuThree.Double.Diagram
open BinaryRail FoamTrace Pigments PrismRungs

variable {A : Type} [Ring A]

def smallMixed (w : SmallWebs.Web) : WebMu.Laurent :=
  let table:=(bracket 0 (SmallWebs.mixed w)).getD {}
  let terms:=table.toList.filter (fun a=>a.1.1=0)
  (terms.map (fun (k,c)=>(k.2,(c:ℤ)))).mergeSort (fun a b=>decide (a.1≤b.1))

def smallRanks (w : SmallWebs.Web) (d : ℤ) := ((bracket 0 (SmallWebs.Doubles.graph w)).getD {}).getD (0,(w.b:ℤ)-d) 0

theorem degree {w : SmallWebs.Web} (ok : SmallWebs.Doubles.correctTop w=true) :
    smallRanks w 0=2 ∧ ∀d<0,smallRanks w d=0 := by
  obtain ⟨t,eq,atTop,above⟩:=SmallWebs.Doubles.degree ok
  simp only [smallRanks,eq,Option.getD_some,sub_zero,atTop,true_and]
  exact fun d h=>above _ (by omega)

def reducedTerm (w : SmallWebs.Web) (z : ℤ) := TermLaw _ (List.range (2^(SmallWebs.bonds w).length))
  (SmallWebs.localFits (SmallWebs.bonds w) (SmallWebs.quotas w)) z

private theorem small_measured {w : SmallWebs.Web} {n : ℕ} (ok : SmallWebs.certified w n=true) {z : ℤ} (T : reducedTerm w z) :
    z.natAbs=n := by
  have H:=rationalize_faithful T.resolution
  change z=_ at H
  rw [show T.contribution=_ from funext T.contributes,red_terms] at H
  change z=(SmallWebs.orientations w).length*(if T.negative then -1 else 1) at H
  rw [(SmallWebs.features _ _ ok).2.2.2.1] at H
  rw [H];cases T.negative <;> simp

/-- All instances of the small drawing argument share this formalization
of the arbitrary paired-face movie. `T` interprets the origin and the
split roots of the same universally drawn *product*. -/
theorem small (w : SmallWebs.Web) (cols : Array Bool) (bb : bounds w=true) (cc : cert w cols bb=true)
    (n : ℕ) (hn : 2≤n) (ok : SmallWebs.certified w n=true) (double : SmallWebs.Doubles.correctTop w=true)
    (F : Foams (drawing w cols bb cc) (smallMixed w)) (Q : GradedEnd A (smallRanks w))
    (T : Product F.universal F.terminal F.pair Q (fixedMiddle (drawing w cols bb cc)))
    (terms : reducedTerm w (F.pair.compose (proj _ F) (inc _ F))) :
    (∀d<0,Subsingleton (Q.group d)) ∧
      Nonempty (Integral n (F.pair.compose (proj _ F) (inc _ F)) (T.through (inc _ F) (proj _ F))) := by
  let D:=drawing w cols bb cc
  obtain ⟨two,neg⟩:=degree double
  let basis:=(degreeBasis Q).reindex (finCongr two)
  have close : unit (F.closed.trace (F.C.ident _)) := F.closed.unit_ident (unit_evaluation _)
  have prim:=UniversalProduct.primitive F.universal F.terminal F.pair T neg (gray_middle D) _
    (path (graph w bb)) (movie_degree D) F.closed.trace F.closed.linear close
  exact ⟨below_zero Q neg,classify basis hn (small_measured ok terms) (T.stack ..) prim⟩

theorem flower (F : Foams flowerDrawing (smallMixed SmallWebs.flower)) (Q : GradedEnd A (smallRanks SmallWebs.flower))
    (T : Product F.universal F.terminal F.pair Q (fixedMiddle flowerDrawing))
    (terms : reducedTerm SmallWebs.flower (F.pair.compose (proj _ F) (inc _ F))) :
    (∀d<0,Subsingleton (Q.group d)) ∧ Nonempty (Integral 2 (F.pair.compose (proj _ F) (inc _ F)) (T.through (inc _ F) (proj _ F))) :=
  small _ _ _ _ _ (by decide) SmallWebs.flower_certificate SmallWebs.Doubles.small.1 F Q T terms

theorem theta (F : Foams thetaDrawing (smallMixed SmallWebs.theta)) (Q : GradedEnd A (smallRanks SmallWebs.theta))
    (T : Product F.universal F.terminal F.pair Q (fixedMiddle thetaDrawing))
    (terms : reducedTerm SmallWebs.theta (F.pair.compose (proj _ F) (inc _ F))) :
    (∀d<0,Subsingleton (Q.group d)) ∧ Nonempty (Integral 3 (F.pair.compose (proj _ F) (inc _ F)) (T.through (inc _ F) (proj _ F))) :=
  small _ _ _ _ _ (by decide) SmallWebs.theta_certificate SmallWebs.Doubles.small.2 F Q T terms

set_option maxHeartbeats 1000000 in
theorem binary {S : Spider} {E : PlanarEvaluation S} {K : RibbonEvaluation.Laws} (n : ℕ) (hn : 4≤n)
    (D : DigonLaw.Rules E) (F : UniversalBinary.Diagrams S E (wordFor n))
    (Q : GradedEnd A (BinaryOrder.endRanks K (wordFor n))) (T : BinaryOrder.Maps K _ F Q)
    (robert : TermLaw _ (allOrientations (wordFor n)).items (fits _) (F.pair.compose (UniversalBinary.proj F) (UniversalBinary.inc F))) :
    (∀d<0,Subsingleton (Q.group d)) ∧ Nonempty (Integral n (F.pair.compose (UniversalBinary.proj F) (UniversalBinary.inc F))
      (T.through (UniversalBinary.inc F) (UniversalBinary.proj F))) := by
  let b:=(degreeBasis Q).reindex (finCongr (BinaryOrder.end_degrees K (wordFor n)).1)
  obtain ⟨neg,prim⟩:=BinaryOrder.unshifted F Q T
  exact ⟨neg,classify b (by omega) (UniversalBinary.binary_full D n hn F robert).2.2.1 (T.stack ..) prim⟩

end MuThree.Application.PhysicalFoamOrder
