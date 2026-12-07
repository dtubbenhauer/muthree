import WebReduction
import MuThree.Double

/-! All finite local inputs to Appendix CD, including every Laurent
coefficient at each of the 23 states, using the explicit graph reductions. -/
namespace MuThree.Double.Diagram
open Fragments

def checkCap := ((bracket 8 capL).map (agrees · leftCap)).getD false

theorem piece_rotations : valid 8 capL = true ∧ valid 16 pieceA = true ∧
    valid 16 pieceD = true ∧ valid 8 capR = true ∧
    states.size = 23 ∧ states.all (valid 8) = true := by native_decide

theorem left_reduction : checkCap = true := by native_decide

theorem right_reductions : ∀ s : State, checkPiece s capR 0 (rightCap s) = true := by native_decide

theorem d_reductions : ∀ s : State, checkPiece s pieceD 8 (matrixD s) = true := by native_decide

theorem a_reductions : ∀ s : State, checkPiece s pieceA 8 (matrixA s) = true := by native_decide

def capTerms : List Term := ((bracket 8 capL).map rowOf).getD []
def rightTerms (s : State) : List Term := ((plugBracket s capR 0).map rowOf).getD []
def transition (m : BinaryRail.Move) (s : State) : List Term :=
  ((plugBracket s (if m=.A then pieceA else pieceD) 8).map rowOf).getD []

theorem cap_terms : capTerms = leftCap := by
  unfold capTerms
  rw [recovered left_reduction]
  rfl

theorem right_terms (s : State) : rightTerms s = rightCap s := by
  unfold rightTerms
  rw [recovered (right_reductions s)]
  rfl

theorem transition_terms (m : BinaryRail.Move) (s : State) : transition m s = matrix m s := by
  cases m <;> unfold transition
  · rw [if_pos rfl,recovered (a_reductions s)]; rfl
  · rw [if_neg (by decide),recovered (d_reductions s)]; rfl

def fragmentSuffix : List BinaryRail.Move → State → Int → Nat
  | [],s => contract (rightTerms s) (fun _ d => if d=0 then 1 else 0)
  | m::ms,s => contract (transition m s) (fragmentSuffix ms)

def fragmentCoefficient (word : List BinaryRail.Move) := contract capTerms (fragmentSuffix word)

theorem fragment_eq (word : List BinaryRail.Move) : fragmentCoefficient word=coefficient word := by
  have eq (w : List BinaryRail.Move) : fragmentSuffix w = suffix w := by
    induction w with
    | nil => funext s d; rw [fragmentSuffix,suffix,right_terms]; rfl
    | cons m ms ih => funext s d; rw [fragmentSuffix,suffix,transition_terms,ih]
  unfold fragmentCoefficient coefficient
  rw [eq,cap_terms]

theorem fragment_leading_coefficient (word : List BinaryRail.Move) :
    fragmentCoefficient word (24+wordCost word)=2 ∧
      ∀ d, 24+wordCost word<d → fragmentCoefficient word d=0 := by
  rw [fragment_eq]
  exact leading_coefficient word

end MuThree.Double.Diagram
