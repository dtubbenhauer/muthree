import WebMu.Revised.Applications
import WebMu.Revised.CoordinateBridge
import WebMu.Revised.CoefficientBridge

/-!
The strip in §§6A–B and Appendix A. The companion file `Spider.lean` uses
the reciprocal of the manuscript's grading variable. Thus [v] in this paper
is `coeff _ (-1)` below. All inputs except for the new prefix and the choice
of the second tail are the prior paper's actual local maps.
-/
namespace MuThree.Strip
open WebMu WebMu.Laurent WebMu.Revised WebMu.Revised.Algebra

open Op in
/-- Sixteen factors displayed in §6B, in printed order. `expand` applies them
right to left. -/
def prefixProgram : List Step :=
  [(y,1),(y,2),(h,2),(h,1),(y,0),(y,4),(h,3),(y,2),
   (y,4),(h,3),(h,2),(y,1),(y,3),(h,2),(h,1),(y,0)]

theorem prefix_types : inputSigns 12 prefixProgram = some [true,true,true] := by decide

def leading : WebMu.Word := [0,0,1,0,1,1,0,0,2,0,2,2]
def omegaWord : WebMu.Word := List.flatten (List.replicate 4 [0,1,2])
def otherEnd : WebMu.Word := [0,0,1,1,2,2]

/-- The actual prefix row (P,-τ⁴) before the change of cut basis. -/
def rawPrefix (i : Nat) : Tensor :=
  if i < 27 then expand prefixProgram (singleton (triple i))
  else scaleTensor (tensorProduct tau2 tau2) (monomial 0 (-1))

/-- All 28 entries of pG⁻¹, with cancellation over the integers. -/
def newPrefix (i : Nat) : Tensor := denseRight ginv rawPrefix i
def prefixEntry (w : WebMu.Word) (i : Fin 28) := (newPrefix i).getD w []

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Scan every stored Laurent monomial for every input, including the correction. -/
theorem prefix_integral_scan :
    (List.range 28).all (fun i => allEntries (newPrefix i) (fun _ p => bounded 0 p)) = true := by
  native_decide

theorem prefix_polynomial (w : WebMu.Word) (i : Fin 28) : Nonpositive (prefixEntry w i) :=
  bounded_nonpositive _ (allEntries_getD _ _
    (List.all_eq_true.mp prefix_integral_scan i.val (List.mem_range.mpr i.isLt)) (fun _ => rfl) w)

theorem prefix_unit_scan : singleConstant (newPrefix 0) leading = true := by native_decide

theorem prefix_unit (w : WebMu.Word) :
    coeff (prefixEntry w 0) 0 = if w = leading then 1 else 0 := by
  simpa only [beq_iff_eq] using singleConstant_getD _ _ prefix_unit_scan w

theorem omega_row : ∀ i : Fin 28,
    coeff (prefixEntry omegaWord i) 0 = if i = 27 then 1 else 0 := by native_decide

/-- Complete sparse Laurent calculation of the second terminal word. -/
theorem other_tail_jet : ∀ i : Fin 28,
    coeff (tailCoordinate (encode otherEnd) i) 0 = 0 ∧
    coeff (tailCoordinate (encode otherEnd) i) (-1) = (if i = 27 then 1 else 0) := by native_decide

theorem other_tail_ABC : coeff (tailCoordinate (encode otherEnd) 5) (-1) = 0 :=
  (other_tail_jet 5).2

def gauged (o : WebMu.Word) (blocks : List Nat) (endWord : Nat) : Laurent :=
  tensorCoefficient interfaceIndices (prefixEntry o) blockCoordinate (tailCoordinate endWord) blocks

/-- Every exterior tensor word is polynomial and the unique constant word is S Mᵏ E. -/
theorem unique_leading (o : WebMu.Word) (blocks : List Nat) (endWord : Nat) :
    Nonpositive (gauged o blocks endWord) ∧ coeff (gauged o blocks endWord) 0 =
      if o = leading ∧ blocks = List.replicate blocks.length (encode wordU) ∧
          endWord = encode wordV then 1 else 0 :=
  tensor_unique_leading_state interfaceIndices interfaceIndices_nodup 0 (interfaceIndices_mem 0)
    prefixEntry blockCoordinate tailCoordinate leading (encode wordU) (encode wordV)
    prefix_polynomial blockCoordinate_nonpositive tailCoordinate_nonpositive
    prefix_unit blockCoordinate_constant tailCoordinate_constant o blocks endWord

/-- The original (ungauged) circuit contraction, before any coordinate changes. -/
def rawTensor (o : WebMu.Word) (blocks : List Nat) (endWord : Nat) : Poly :=
  pairing interfaceIndices (fun i => ofList ((rawPrefix i).getD o []))
    (wordAction interfaceIndices originalBlock (originalTail endWord) blocks)

theorem original_equals_gauged (o : WebMu.Word) (blocks : List Nat) (endWord : Nat) :
    ofList (gauged o blocks endWord) = rawTensor o blocks endWord := by
  rw [gauged, ofList_tensorCoefficient]
  have hp : (fun i : Fin 28 => ofList (prefixEntry o i)) = rowmul interfaceIndices
      (fun i : Fin 28 => ofList ((rawPrefix i).getD o [])) inverseGaugeMatrix := by
    funext i; exact denseRight_poly ginv rawPrefix i o
  have hb : (fun e (i j : Fin 28) => ofList (blockCoordinate e i j)) =
      fun e => matmul interfaceIndices
        (matmul interfaceIndices gaugeMatrix (originalBlock e)) inverseGaugeMatrix :=
    funext fun e => funext fun i => funext fun j => block_gauge e i j
  have ht : (fun i : Fin 28 => ofList (tailCoordinate endWord i)) =
      action interfaceIndices gaugeMatrix (originalTail endWord) :=
    funext (tail_gauge endWord)
  rw [hp,hb,ht]
  exact gauge_cancellation interfaceIndices interfaceIndices_nodup interfaceIndices_mem
    gaugeMatrix inverseGaugeMatrix gauge_inverse _ _ _ _

def repeatedBlock := encode wordBlock
def endCode (second : Bool) := encode (if second then otherEnd else wordEnd)

/-- Terminal constants vanish in all 28 states, so the derivative can only
come from the tail. The two live rows are 5=ABC and 27=scalar. -/
theorem terminal_zero (second : Bool) (i : Fin 28) :
    coeff (tailCoordinate (endCode second) i) 0 = 0 := by
  cases second
  · exact selected_tail_constant i
  · exact (other_tail_jet i).1

def propagated (second : Bool) (k : Nat) (i : Fin 28) : Int :=
  intIterate interfaceIndices (fun i j => coeff (blockCoordinate repeatedBlock i j) 0)
    (fun j => coeff (tailCoordinate (endCode second) j) (-1)) k i

theorem readout (second : Bool) (k : Nat) :
    coeff (gauged omegaWord (List.replicate k repeatedBlock) (endCode second)) (-1) =
      propagated second k 27 := by
  rw [gauged, tensorCoefficient, wordIterate_replicate, coeff_sum]
  simp only [List.map_map, Function.comp_def]
  let a := blockCoordinate repeatedBlock
  let q := tailCoordinate (endCode second)
  have hz := iterate_zero_constant interfaceIndices a q (blockCoordinate_nonpositive _)
    (tailCoordinate_nonpositive _) (terminal_zero second) k
  have hrow : (fun i => coeff (mul (prefixEntry omegaWord i)
      (iterate interfaceIndices a q k i)) (-1)) =
      fun i => if i = 27 then coeff (iterate interfaceIndices a q k i) (-1) else 0 := by
    funext i
    rw [coeff_mul_neg_one _ _ (prefix_polynomial _ i)
      (iterate_nonpositive _ a q (blockCoordinate_nonpositive _) (tailCoordinate_nonpositive _) k i),
      hz i, omega_row]
    split <;> simp_all
  change (interfaceIndices.map (fun i => coeff (mul _ (iterate _ a q k i)) (-1))).sum = _
  rw [hrow, sum_delta _ interfaceIndices_nodup, if_pos (interfaceIndices_mem 27)]
  exact congrFun (iterate_first_of_zero_constant _ a q (blockCoordinate_nonpositive _)
    (tailCoordinate_nonpositive _) (terminal_zero second) k) 27

theorem propagate_ABC (s : Bool) (k : Nat) :
    propagated s (k+1) 5 = propagated s k 27 := by
  have h := intStep_closedRow interfaceIndices interfaceIndices_nodup
    (fun i j => coeff (blockCoordinate repeatedBlock i j) 0) 5 27 (interfaceIndices_mem 27)
    1 (fun i => by simpa [Fin.ext_iff] using selected_ABC_constant i) (propagated s k)
  simpa only [Int.one_mul] using h

theorem propagate_scalar (s : Bool) (k : Nat) :
    propagated s (k+1) 27 = 2 * propagated s k 5 := by
  exact intStep_closedRow interfaceIndices interfaceIndices_nodup
    (fun i j => coeff (blockCoordinate repeatedBlock i j) 0) 27 5 (interfaceIndices_mem 5)
    2 (fun i => by simpa [Fin.ext_iff] using selected_scalar_constant i) (propagated s k)

theorem two_steps (s : Bool) (k : Nat) : propagated s (k+2) 27 = 2 * propagated s k 27 := by
  rw [propagate_scalar, propagate_ABC]

theorem initial_even : propagated false 0 27 = 0 ∧ propagated true 0 27 = 1 :=
  ⟨selected_tail_first 27, by simpa using (other_tail_jet 27).2⟩

theorem initial_odd : propagated false 1 27 = 2 ∧ propagated true 1 27 = 0 := by
  rw [show 1=0+1 by rfl, propagate_scalar, propagate_scalar]
  have h₁ : propagated false 0 5 = 1 := selected_tail_first 5
  have h₂ : propagated true 0 5 = 0 := other_tail_ABC
  rw [h₁,h₂]; decide

def linearPair (k : Nat) : Int × Int :=
  (coefficient (rawTensor omegaWord (List.replicate k repeatedBlock) (endCode false)) (-1),
   coefficient (rawTensor omegaWord (List.replicate k repeatedBlock) (endCode true)) (-1))

theorem linearPair_propagated (k : Nat) :
    linearPair k = (propagated false k 27, propagated true k 27) := by
  unfold linearPair
  rw [← original_equals_gauged, ← original_equals_gauged]
  exact Prod.ext (readout false k) (readout true k)

theorem pair_even (r : Nat) : linearPair (2*r) = (0,(2:Int)^r) := by
  rw [linearPair_propagated]
  induction r with
  | zero => exact Prod.ext initial_even.1 (by simpa using initial_even.2)
  | succ r ih =>
    have h₁ := congrArg Prod.fst ih
    have h₂ := congrArg Prod.snd ih
    simp only [Prod.fst,Prod.snd] at h₁ h₂
    rw [Nat.mul_succ, two_steps, two_steps, h₁, h₂]
    simp [Int.pow_succ, Int.mul_comm]

theorem pair_odd (r : Nat) : linearPair (2*r+1) = ((2:Int)^(r+1),0) := by
  rw [linearPair_propagated]
  induction r with
  | zero => exact Prod.ext (by simpa using initial_odd.1) initial_odd.2
  | succ r ih =>
    have h₁ := congrArg Prod.fst ih
    have h₂ := congrArg Prod.snd ih
    simp only [Prod.fst,Prod.snd] at h₁ h₂
    rw [show 2*(r+1)+1=(2*r+1)+2 by omega, two_steps, two_steps, h₁, h₂]
    simp [Int.pow_succ, Int.mul_comm]

theorem strip_linear_coefficients (k : Nat) :
    linearPair k = if k%2=0 then (0,(2:Int)^(k/2)) else ((2:Int)^((k+1)/2),0) := by
  by_cases he : k%2=0
  · rw [if_pos he]
    calc
      linearPair k = linearPair (2*(k/2)) := congrArg _ (by omega)
      _ = _ := pair_even _
  · rw [if_neg he]
    calc
      linearPair k = linearPair (2*(k/2)+1) := congrArg _ (by omega)
      _ = _ := by simpa only [show (k+1)/2=k/2+1 by omega] using pair_odd (k/2)

end MuThree.Strip
