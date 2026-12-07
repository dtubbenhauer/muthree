import BinaryRail
import MuThree.DoubleData

/-! Appendix C, Lemma CD.1. Evaluate the submitted 23-state Laurent matrices by
coefficient convolution and prove their leading term for every word. This
module takes the explicit tables as data. A web reduction deriving those
tables from the drawings is a separate mathematical obligation. -/

namespace MuThree.Double

open BinaryRail (Move)

/-- The coefficient of degree `d` after multiplying one sparse Laurent row
by a column of Laurent series. -/
def contract (row : List Term) (tail : State → Int → Nat) (d : Int) : Nat :=
  (row.map fun (j, e, c) => c * tail j (d - e)).sum

private def bounded (row : List Term) (p : State → Int) (b : Int) : Bool :=
  row.all fun (j, e, _) => decide (e + p j ≤ b)

/-- Keep the target and multiplicity of every term attaining the budget. -/
private def sharp (row : List Term) (p : State → Int) (b : Int) : List (State × Nat) :=
  row.filterMap fun (j, e, c) => if e + p j = b then some (j, c) else none

private theorem contract_above (row : List Term) (p : State → Int) (b k d : Int)
    (tail : State → Int → Nat) (bound : bounded row p b = true)
    (support : ∀ j q, p j + k < q → tail j q = 0) (high : b + k < d) :
    contract row tail d = 0 := by
  induction row with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨j, e, c⟩ := entry
    simp [bounded] at bound
    have h := support j (d-e) (by omega)
    simpa [contract, h] using ih (by simpa [bounded] using bound.2)

private theorem contract_at (row : List Term) (p : State → Int) (b k : Int)
    (tail : State → Int → Nat) (bound : bounded row p b = true)
    (support : ∀ j q, p j + k < q → tail j q = 0) :
    contract row tail (b+k) =
      ((sharp row p b).map fun (j,c) => c * tail j (p j+k)).sum := by
  induction row with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨j, e, c⟩ := entry
    simp [bounded] at bound
    have restValue :=  ih (by simpa [bounded] using bound.2)
    by_cases hit : e + p j = b
    · have h : b+k-e = p j+k := by omega
      simpa [contract, sharp, hit, h] using congrArg (c * tail j (p j+k) + ·) restValue
    · have h := support j (b+k-e) (by omega)
      simpa [contract, sharp, hit, h] using restValue

def cost : Move → Int
  | .A => 10
  | .D => 6

def wordCost (w : List Move) : Int := (w.map cost).sum

def matrix : Move → State → List Term
  | .A => matrixA
  | .D => matrixD

private def critical (i : State) : Bool := i == 0 || i == 3 || i == 8 || i == 17

private def target : Move → State → State
  | .A, i => if i == 3 || i == 8 then 3 else 0
  | .D, i => if i == 3 || i == 8 then 8 else 17

private def unitCoeff (_ : State) (d : Int) : Nat := if d = 0 then 1 else 0

def suffix : List Move → State → Int → Nat
  | [], i => contract (rightCap i) unitCoeff
  | m :: w, i => contract (matrix m i) (suffix w)

def coefficient (w : List Move) : Int → Nat := contract leftCap (suffix w)

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem right_bounds : ∀ i : State, bounded (rightCap i) (fun _ => 0) (suffixPotential i) = true := by decide
private theorem right_sharp : ∀ i : State, critical i = true →
    contract (rightCap i) unitCoeff (suffixPotential i) = 1 := by decide
private theorem step_bounds (m : Move) : ∀ i : State,
    bounded (matrix m i) suffixPotential (cost m + suffixPotential i) = true := by
  cases m <;> decide
private theorem step_sharp (m : Move) : ∀ i : State, critical i = true →
    sharp (matrix m i) suffixPotential (cost m + suffixPotential i) = [(target m i, 1)] ∧
    critical (target m i) = true := by cases m <;> decide
private theorem left_bounds : bounded leftCap suffixPotential 24 = true := by decide
private theorem left_sharp : sharp leftCap suffixPotential 24 = [(8, 1), (17, 1)] := by decide

private theorem suffix_invariant (w : List Move) :
    (∀ i q, suffixPotential i + wordCost w < q → suffix w i q = 0) ∧
    (∀ i, critical i = true → suffix w i (suffixPotential i + wordCost w) = 1) := by
  induction w with
  | nil =>
    constructor
    · intro i q h
      apply contract_above _ (fun _ => 0) (suffixPotential i) 0 q _ (right_bounds i)
      · intro j d hd
        simp [unitCoeff, show d ≠ 0 by omega]
      · simpa [wordCost] using h
    · simpa [suffix, wordCost] using right_sharp
  | cons m w ih =>
    obtain ⟨support, top⟩ := ih
    constructor
    · intro i q h
      apply contract_above _ suffixPotential (cost m + suffixPotential i) (wordCost w) q _
        (step_bounds m i) support
      simpa [wordCost, Int.add_assoc, Int.add_left_comm, Int.add_comm] using h
    · intro i hi
      obtain ⟨edges, hc⟩ := step_sharp m i hi
      have h := contract_at _ suffixPotential _ (wordCost w) _ (step_bounds m i) support
      rw [edges] at h
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.one_mul] at h
      rw [top _ hc] at h
      simpa [suffix, wordCost, Int.add_assoc, Int.add_left_comm, Int.add_comm] using h

/-- The entire sparse Laurent product has degree 24 + sum of the letter
weights and leading coefficient two, including the empty word. -/
theorem leading_coefficient (w : List Move) :
    coefficient w (24 + wordCost w) = 2 ∧
    ∀ d, 24 + wordCost w < d → coefficient w d = 0 := by
  obtain ⟨support, top⟩ := suffix_invariant w
  constructor
  · have h := contract_at _ suffixPotential 24 (wordCost w) _ left_bounds support
    rw [left_sharp] at h
    have h8 := top 8 (by decide)
    have h17 := top 17 (by decide)
    simpa [coefficient, h8, h17] using h
  · intro d hd
    exact contract_above _ suffixPotential 24 (wordCost w) d _ left_bounds support hd

end MuThree.Double
