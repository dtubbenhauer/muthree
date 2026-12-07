import MuThree.StripCircuit
import MuThree.StripRawGeometry
import MuThree.RedGrading
import MuThree.AffineBandPerms

/-! Both assertions in Remark 6B.1. The uncorrected and correction circuits
are evaluated separately, and the selected rims use the unreduced chart darts. -/
namespace MuThree.Strip.Remark
open WebMu WebMu.Laurent WebMu.Revised WebMu.Revised.Algebra WebMu.Revised.Bar
open WebMu.Revised.WebCanonical
/-- The raw web at k=0, before adding the negative six-tripod summand. -/
def rawZero : Circuit [] (boundarySigns 0) :=
  .compose (interfaceCircuit 0).1 (.tensor mainCap (.identity (exterior 0)))

def upperPolynomial := Laurent.sum ((List.finRange 27).map (fun i : Fin 27 =>
  Laurent.mul ((rawPrefix i).getD omegaWord []) (rawQ.getD (triple i++wordEnd) [])))

theorem raw_scan : upperPolynomial = [(-6,2),(-4,11),(-2,7),(0,1)] := by native_decide

/-- The companion uses the inverse grading variable. This is the complete
Laurent polynomial of the interpreted uncorrected spider, at the submitted word. -/
theorem raw_coordinate (R : BarReferences) (A : AtomicCoordinates R) :
    A.coord _ (R.interpret rawZero R.vacuum) (omegaWord ++ wordEnd) =
      ofList [(-6,2),(-4,11),(-2,7),(0,1)] := by
  let C := A.toCoordinateReferences
  change C.coord _ (R.interpret (.tensor mainCap (.identity _))
    (R.interpret (interfaceCircuit 0).1 R.vacuum)) _ = _
  rw [coord_tensor_triple R C mainCap (exterior 0) _ omegaWord wordEnd
    (by native_decide) (by native_decide), ← raw_scan, upperPolynomial,ofList_total]
  apply total_congr_mem
  intro i _
  rw [mainCap_correct i,ofList_mul]
  apply congrArg _
  have h := upperCoordinate_nil R C wordEnd i (by native_decide)
  simpa [upperCoordinate] using h
end MuThree.Strip.Remark
namespace MuThree.Strip.Remark
open RawGeometry RedGrading
/-- In the face labels supplied by the actual prefix/block charts. -/
def hex : Graph where
  v := 6
  e := 6
  ends i := ([(0,2),(2,3),(3,1),(1,5),(5,4),(4,0)] : List (Fin 6 × Fin 6))[i.val]!
  half _ := 3

def adjacency (i j : Fin 6) := (List.finRange 6).countP fun e =>
  (hex.ends e == (i,j)) || (hex.ends e == (j,i))

theorem selected_edges {k j : Nat} (hj : j ∈ chosen k) :
    ((List.range 6).map fun i => (List.range 6).map (petalEdges (blocks k j) (blocks k (j+1)) i)) =
    ((List.finRange 6).map fun i => (List.finRange 6).map (adjacency i)) := by
  rw [(actual_flower (Nat.lt_succ_of_le (chosen_positive hj).2.1)).2]
  native_decide

/-- On the outgoing three physical joining edges of chart l, a selected
flower can occur only when that edge is on its own seam. This includes
the near endpoints of the two split petal faces in the next chart. -/
def touches (p : Piece) (w : List Nat) : Bool :=
  ((terminals (graph p)).take 3).any fun d => w.contains d || w.contains (graph p).mate[d]!

theorem seam_support {k j l : Nat} (hl : l<k+1)
    (hit : (rawRim k j l).any (touches (blocks k l))=true) : j=l := by
  by_cases ne : j=l
  · exact ne
  by_cases h : l=j+1
  · have hm : blocks k l=.M := by simp [blocks,show l≠0 by omega,show l≠k+1 by omega]
    have no : (previousRim .M).any (touches .M)=false := by native_decide
    unfold rawRim at hit
    rw [if_neg (Ne.symm ne),if_pos h,hm,no] at hit
    contradiction
  · simp [rawRim,h,Ne.symm ne] at hit

theorem physical_separation {k i j : Nat} (hi : i∈chosen k) (hj : j∈chosen k) (hij : i<j) :
    (∀ l, rawRim k i l=[] ∨ rawRim k j l=[]) ∧
    (∀ l<k+1, ¬ ((rawRim k i l).any (touches (blocks k l))=true ∧
                  (rawRim k j l).any (touches (blocks k l))=true)) := by
  refine ⟨chosen_separate hi hj hij,?_⟩
  intro l hl both
  exact (Nat.ne_of_lt hij) ((seam_support hl both.1).trans (seam_support hl both.2).symm)

/-- The grey legs on a vertex have a single pair; every fitting orientation
of a cycle has level zero. Both statements use Robert's level on the actual
edge incidence, and the same bits include the closing edge. -/
theorem ring_data :
    (∀a : Fin 6, grayPairs hex a=1) ∧
    ((Affine.bitWords 6).filter (fitting hex)).length=2 ∧
    ((Affine.bitWords 6).filter (fitting hex)).all (fun o=> decide (total hex o=0))=true := by
  native_decide

abbrev Orientation := Fin 6 → Bool
def assignments : List Nat → List (List Orientation)
  | [] => [[]]
  | _::js => (assignments js).flatMap fun t => (Affine.bitWords 6).map (fun o => o::t)
def fits (os : List Orientation) := os.all (fitting hex)

private theorem head_count (t : List Orientation) :
    (((Affine.bitWords 6).map (fun o=>o::t)).filter fits).length =
       if fits t then 2 else 0 := by
  cases ht : fits t <;>
    simp only [fits] at ht <;>
    simp [fits,List.filter_map,Function.comp_def,ht,ring_data.2.1]

theorem fitted_count (js : List Nat) :
    ((assignments js).filter fits).length=2^js.length := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [assignments,List.filter_flatMap,List.length_flatMap]
    have count (xs : List (List Orientation)) :
        (xs.map (fun t => (((Affine.bitWords 6).map (fun o=>o::t)).filter fits).length)).sum =
          (xs.filter fits).length*2 := by
      induction xs with
      | nil => rfl
      | cons a l h =>
        simp only [List.map_cons,List.sum_cons]
        rw [head_count]
        cases ht : fits a <;> simp [ht,h,Nat.add_mul,Nat.add_comm]
    rw [count,ih]
    simp [Nat.pow_succ]

end MuThree.Strip.Remark
namespace MuThree.Strip.Remark
open RawGeometry RedGrading MixedHom
open WebMu WebMu.Laurent WebMu.Revised WebMu.Revised.Algebra WebMu.Revised.Bar
open WebMu.Revised.WebCanonical

theorem whole_roster (js : List Nat) :
    (assignments js).Nodup ∧ ∀os, os ∈ assignments js ↔ os.length=js.length := by
  induction js with
  | nil => simp [assignments]
  | cons j js ih =>
    refine ⟨Affine.Band.flat_unique _ _ (fun t o => o :: t) ih.1
      (Affine.bitWords_nodup 6) (by intro a b x y eq; exact
        ⟨(List.cons.inj eq).2,(List.cons.inj eq).1⟩),?_⟩
    intro os
    cases os with
    | nil => simp [assignments]
    | cons o t => simp [assignments,ih.2,OrdinaryPlanar.words_complete]

/-- Actual alternately selected petal rings before correction, with the
uniform rational Robert resolution at the boundary of the foam model.
Neither the coefficient nor the fitted orientation count is an input. -/
theorem signed_scalar (k : Nat) (P : Presentation) (composite cylinder : State P) (negative : Bool)
    (resolution : ∀ t, rationalize (evaluate P t composite)=rationalize
      (((assignments (chosen k)).map fun o => if fits o then
        (if negative then -1 else 1)*evaluate P t cylinder else 0).sum)) :
    composite=scale P ((if negative then -1 else 1)*(2:Int)^((k+1)/2)) cylinder := by
  have h := integral_red_count P composite cylinder (assignments (chosen k)) fits negative resolution
  rw [fitted_count,chosen_count] at h
  simpa using h

def correctionZero : Circuit [] (boundarySigns 0) :=
  .compose (interfaceCircuit 0).2 (.tensor scalarCap (.identity (exterior 0)))

theorem correction_coordinate (R : BarReferences) (A : AtomicCoordinates R) :
    A.coord _ (R.interpret correctionZero R.vacuum) (omegaWord ++ wordEnd) =
      ofList [(0,-1)] := by
  let C := A.toCoordinateReferences
  change C.coord _ (R.interpret (.tensor scalarCap (.identity _))
    (R.interpret (interfaceCircuit 0).2 R.vacuum)) _ = _
  refine (coord_tensor_scalar R C scalarCap (exterior 0)
    (R.interpret (interfaceCircuit 0).2 R.vacuum) omegaWord wordEnd
    (by native_decide) (by native_decide)).trans ?_
  have h := lowerCoordinate_nil R C wordEnd (by native_decide)
  change C.coord _ (R.interpret (interfaceCircuit 0).2 R.vacuum) wordEnd = _ at h
  rw [h,←ofList_mul]
  apply congrArg ofList
  native_decide

theorem other_corrected (R : BarReferences) (A : AtomicCoordinates R) :
    coefficient (A.coord _ (R.interpret (stripCircuit 0) R.vacuum) (omegaWord++otherEnd)) (-1)=1 := by
  have h := circuit_coordinate R A omegaWord [] otherEnd (by native_decide)
    (by simp) (by native_decide)
  rw [show ([] : List Word).flatten++otherEnd=otherEnd by rfl] at h
  refine (congrArg (fun p=>coefficient p (-1)) h).trans ?_
  exact congrArg Prod.snd (pair_even 0)

end MuThree.Strip.Remark

namespace MuThree.Strip.Remark
open RawGeometry RedGrading MixedHom

theorem chosen_nodup (k : Nat) : (chosen k).Nodup := by
  unfold chosen
  apply List.pairwise_map.mpr
  exact (List.nodup_range).imp (by intro a b ne eq; apply ne; omega)

/-- One signed identity for the actual alternate flowers. The red-graph
incidences, the zero levels and the two grey half-edges are checked before
using Robert's orientation resolution for the resulting foam. -/
theorem physical_roster (k : Nat) :
    (∀ j ∈ chosen k,
      ((List.range 6).map fun i => (List.range 6).map (petalEdges (blocks k j) (blocks k (j+1)) i)) =
      ((List.finRange 6).map fun i => (List.finRange 6).map (adjacency i))) ∧
    (∀ i ∈ chosen k, ∀ j ∈ chosen k, i<j →
      (∀ l, rawRim k i l=[] ∨ rawRim k j l=[]) ∧
      (∀ l<k+1, ¬ ((rawRim k i l).any (touches (blocks k l))=true ∧
                    (rawRim k j l).any (touches (blocks k l))=true))) ∧
    (∀ a : Fin 6, degree hex a=2 ∧ grayPairs hex a=1) ∧
    (Exact hex) ∧
    ((assignments (chosen k)).filter fits).length=2^((k+1)/2) := by
  refine ⟨fun _ hj => selected_edges hj, fun _ hi _ hj hij => physical_separation hi hj hij,
    ?_, ⟨fun _=>true,?_,?_⟩,?_⟩
  · native_decide
  · native_decide
  · native_decide
  · rw [fitted_count,chosen_count]
end MuThree.Strip.Remark
namespace MuThree.Strip.Remark
open RawGeometry RedGrading MixedHom

/-- The hypotheses for applying Robert's local resolution to any disjoint
set of induced hexagonal red cycles in an uncorrected strip. -/
structure InducedCycles (k : Nat) (js : List Nat) : Prop where
  nodup : js.Nodup
  range : ∀ j ∈ js, j<k+1
  edges : ∀ j ∈ js,
    ((List.range 6).map fun i => (List.range 6).map (petalEdges (blocks k j) (blocks k (j+1)) i)) =
    ((List.finRange 6).map fun i => (List.finRange 6).map (adjacency i))
  separated : ∀ i ∈ js, ∀ j ∈ js, i<j →
    (∀ l, rawRim k i l=[] ∨ rawRim k j l=[]) ∧
    (∀ l<k+1, ¬ ((rawRim k i l).any (touches (blocks k l))=true ∧
                  (rawRim k j l).any (touches (blocks k l))=true))

/-- Robert's uniform evaluation of the reduction followed by its reflection,
on the orientation set of any disjoint family of hexagonal red cycles. -/
structure Robert where
  state (k : Nat) (js : List Nat) : Presentation
  composite (k : Nat) (js : List Nat) : State (state k js)
  cylinder (k : Nat) (js : List Nat) : State (state k js)
  negative (k : Nat) (js : List Nat) : Bool
  resolve (k js) (induced : InducedCycles k js) (exactCycle : Exact hex)
    (onePair : ∀ a : Fin 6, grayPairs hex a=1) (t : (state k js).Test) :
    rationalize (evaluate _ t (composite k js))=rationalize
      (((assignments js).map fun o=> if fits o then
        (if negative k js then -1 else 1)*evaluate _ t (cylinder k js) else 0).sum)

theorem physical_scalar (R : Robert) (k : Nat) :
    R.composite k (chosen k)=scale _ ((if R.negative k (chosen k) then -1 else 1)*
      (2:Int)^((k+1)/2)) (R.cylinder k (chosen k)) := by
  have G := physical_roster k
  exact signed_scalar k _ _ _ _ (R.resolve k _ ⟨chosen_nodup k,
    fun _ hj=> Nat.lt_succ_of_le (chosen_positive hj).2.1,G.1,G.2.1⟩
    G.2.2.2.1 (fun a=>(G.2.2.1 a).2))
end MuThree.Strip.Remark
