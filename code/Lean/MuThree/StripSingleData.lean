import MuThree.StripFork
import MuThree.StripOrdinaryCoordinates

/-! Proposition 6D.1 at n=1, for the true standard coordinates and actual
minimum representatives. Only degrees ≥−1 need survive the six forks. -/
namespace MuThree.StripMass.SingleKL
open WebMu WebMu.Laurent WebMu.Revised WebMu.Revised.Algebra WebMu.Revised.Bar
open WebMu.Revised.Family WebMu.Revised.WebCanonical
open MuThree.Strip MuThree.Strip.Minimal MuThree.StripMass.Circuits

set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] web matching fork

def signedB : Circuit [] oneData.output := .add (web oneData) (.neg (matching oneData))
def signedCoords : Tensor := evalSparse signedB []
def small : Tensor := bindSparse (TruncatedGrowth.pruneMap (-1) signedCoords) (evalSparse (fork oneData.output))
def lead : WebMu.Word := [0,0,0,1,0,1,1,1,0,2,0,2,2,2,1,2,1,2]
def upperWord : Family.Word := lead.map decodeLetter
def upperIndex : TensorWord (forkSigns oneData.output) := ⟨lead,by decide⟩
def upperPermutation := permutation upperWord

def ones (m : Tensor) : List Family.Word :=
  (m.toList.filter (fun (_,p) => coeff p (-1)=1)).map (fun (w,_) => w.map decodeLetter)

def validLinear (w : WebMu.Word) (p : Laurent) : Bool :=
  validWord 18 w && (coeff p (-1)=0 || coeff p (-1)=1)
def balancedSix (w : Family.Word) : Bool := count .A w=6 && count .B w=6 && count .C w=6

theorem compact_check : allEntries small validLinear=true ∧
    allEntries small (fun _ p => bounded 0 p)=true ∧ singleConstant small lead=true ∧
    (ones small).length=66 ∧ (ones small).Nodup ∧ (ones small).all balancedSix=true := by native_decide

/-- Check the order of the full forked coordinate support of the drawn W,
including all degrees. This determines the manuscript's leading boundary
choice independently of the corrected vector. -/
theorem web_support_check : allEntries (evalSparse (web oneData) [])
    (fun u _ => allEntries (evalSparse (fork oneData.output) u) (fun w _ => decide (lead≤w)))=true ∧
    coeff ((evalSparse (web oneData) []).getD [0,0,0,0,1,1,1,1,2,2,2,2] []) 0=1 := by native_decide

end MuThree.StripMass.SingleKL
