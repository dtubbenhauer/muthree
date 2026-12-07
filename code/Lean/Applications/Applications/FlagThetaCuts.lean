import Applications.FlagBradenDrawing
import MuThree.FlagForms

/-! Example 4E.1. Read both cuts from consecutive sectors of the same
two-flower disk and the same nine-arc matching. Certify shortest paths
on the dual graph and recover both standard tableaux at each cut. -/
noncomputable section
namespace MuThree.Application.FlagThetaCuts
open FlagDiskDrawing FlagRibbonDistances FlagPhysicalFamily FlagEveryCut
open MuThree.SmallWebs MuThree.FlagLabels FlagMatchingTable
open WebMu.Revised.RSKBumping WebMu.Revised.Family

private theorem finiteTheta : FiniteWeb SmallWebs.theta := by constructor <;> native_decide
private abbrev D := Fin SmallWebs.theta.g.size
private abbrev B := smallRibbon SmallWebs.theta finiteTheta
private def representatives : Array ℕ := #[36, 19, 28, 43, 25, 31, 68, 22, 58, 98, 63, 104, 125, 93, 131, 137, 117, 132, 18, 19, 36, 18, 22, 19, 24, 25, 28, 24, 28, 43, 30, 31, 25, 30, 25, 24, 36, 31, 30, 39, 24, 43, 39, 43, 68, 45, 30, 24, 45, 24, 39, 18, 36, 30, 18, 30, 45, 57, 58, 22, 57, 22, 18, 63, 58, 57, 98, 39, 68, 69, 45, 39, 69, 39, 98, 75, 18, 45, 75, 45, 69, 81, 57, 18, 81, 18, 75, 87, 63, 57, 87, 57, 81, 93, 63, 87, 104, 69, 98, 125, 75, 69, 125, 69, 104, 105, 81, 75, 105, 75, 125, 111, 87, 81, 111, 81, 105, 117, 93, 87, 117, 87, 111, 131, 105, 125, 137, 111, 105, 137, 105, 131, 132, 117, 111, 132, 111, 137]
private def levelsA : Array ℕ := #[4, 4, 2, 1, 3, 4, 0, 4, 5, 1, 5, 2, 3, 6, 4, 5, 6, 6, 3, 4, 4, 3, 4, 4, 2, 3, 2, 2, 2, 1, 3, 4, 3, 3, 3, 2, 4, 4, 3, 1, 2, 1, 1, 1, 0, 2, 3, 2, 2, 2, 1, 3, 4, 3, 3, 3, 2, 4, 5, 4, 4, 4, 3, 5, 5, 4, 1, 1, 0, 2, 2, 1, 2, 1, 1, 3, 3, 2, 3, 2, 2, 4, 4, 3, 4, 3, 3, 5, 5, 4, 5, 4, 4, 6, 5, 5, 2, 2, 1, 3, 3, 2, 3, 2, 2, 4, 4, 3, 4, 3, 3, 5, 5, 4, 5, 4, 4, 6, 6, 5, 6, 5, 5, 4, 4, 3, 5, 5, 4, 5, 4, 4, 6, 6, 5, 6, 5, 5]
private def levelsB : Array ℕ := #[3, 4, 1, 0, 2, 3, 1, 4, 5, 2, 5, 3, 3, 6, 4, 5, 6, 6, 3, 4, 3, 3, 4, 4, 1, 2, 1, 1, 1, 0, 2, 3, 2, 2, 2, 1, 3, 3, 2, 1, 1, 0, 1, 0, 1, 2, 2, 1, 2, 1, 1, 3, 3, 2, 3, 2, 2, 4, 5, 4, 4, 4, 3, 5, 5, 4, 2, 1, 1, 2, 2, 1, 2, 1, 2, 3, 3, 2, 3, 2, 2, 4, 4, 3, 4, 3, 3, 5, 5, 4, 5, 4, 4, 6, 5, 5, 3, 2, 2, 3, 3, 2, 3, 2, 3, 4, 4, 3, 4, 3, 3, 5, 5, 4, 5, 4, 4, 6, 6, 5, 6, 5, 5, 4, 4, 3, 5, 5, 4, 5, 4, 4, 6, 6, 5, 6, 5, 5]
set_option maxRecDepth 12000 in
private def point (d : D) : D := ⟨representatives[d.val]!%138,by change _<138; omega⟩

private def cut (b : Bool) := if b then 14 else 13
private def level (b : Bool) (d : D) : ℕ := (if b then levelsB else levelsA)[d.val]!
private def before (b : Bool) (j : ℕ) : D :=
  let ls:=((SmallWebs.walk SmallWebs.theta 5).filter (·<SmallWebs.theta.b)).reverse
  ⟨(ls[((cut b+j)%18)%ls.length]?.getD 5)%SmallWebs.theta.g.size,Nat.mod_lt _ finiteTheta.nonempty⟩

set_option maxRecDepth 12000 in
private theorem check (b : Bool) : Certificate B (before b 0) (level b) point 150 := by
  cases b <;> constructor <;> native_decide

private theorem measured (b : Bool) (j : ℕ) :
    (reroot FlagDiskDrawing.theta 18 (cut b)).distance j=level b (before b j) :=
  by
  change (FlagDiskDrawing.dual B).dist (face B (before b 0)) (face B (before b j))=_
  exact distance (check b) _

private theorem pocketA (j : ℕ) :
    (reroot (cups 9) 18 13).distance j=
      let v:=FlagMatchingTable.region 9 ((13+j)%18)
      if v=some (6:Fin 9) then 0 else if v=none then 1 else 2 := fromPocket 6 _

private theorem pocketB (j : ℕ) :
    (reroot (cups 9) 18 14).distance j=((14+j)%18)%2 := by
  exact FlagMatchingTable.read_depth (j:=(14+j)%18) (r:=9) (by omega)

def traceValues (d : ℕ→ℕ) := (List.range 19).map (fun j=>(d j:ℤ))

abbrev trace (D : DualDrawing) := traceValues D.distance

def lowerA : List ℕ := [1,4,3,2,7,6,5,10,9,8,13,12,11]
def upperA : List ℕ := [4,6,7,1,10,12,2,13,3,8,9,11,5]

theorem weights :
    smallLegWeights SmallWebs.theta 5 13 false=[2,2,1,1,2,2,1,1,2,2,1,1,2,2,1,2,1,1] ∧
    smallLegWeights SmallWebs.theta 5 14 false=[2,1,1,2,2,1,1,2,2,1,1,2,2,1,2,1,1,2] := by native_decide

def readTable (b side : Bool) (D : DualDrawing) :=
  standardized (rawRows side 9 (Braden.depthColumns (smallLegWeights SmallWebs.theta 5 (cut b) false)
    (trace (reroot D 18 (cut b)))))

private theorem highA : trace (reroot FlagDiskDrawing.theta 18 13)=[0,1,2,3,4,4,4,4,5,5,6,6,6,5,4,3,2,1,0] := by
  change (List.range 19).map (fun j=>((reroot FlagDiskDrawing.theta 18 13).distance j:ℤ))=_
  simp_rw [show ∀j,(reroot FlagDiskDrawing.theta 18 13).distance j=level false (before false j) from measured false]
  native_decide

private theorem highB : trace (reroot FlagDiskDrawing.theta 18 14)=[0,1,2,3,3,4,4,5,5,6,6,6,5,4,3,3,2,1,0] := by
  change (List.range 19).map (fun j=>((reroot FlagDiskDrawing.theta 18 14).distance j:ℤ))=_
  simp_rw [show ∀j,(reroot FlagDiskDrawing.theta 18 14).distance j=level true (before true j) from measured true]
  native_decide

private theorem lowA : trace (reroot (cups 9) 18 13)=[0,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,0] := by
  change (List.range 19).map (fun j=>((reroot (cups 9) 18 13).distance j:ℤ))=_
  simp_rw [pocketA]
  native_decide

private theorem lowB : trace (reroot (cups 9) 18 14)=[0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0] := by
  change (List.range 19).map (fun j=>((reroot (cups 9) 18 14).distance j:ℤ))=_
  simp_rw [pocketB]
  native_decide

theorem arraysA :
    computation lowerA=⟨readTable false false (cups 9),readTable false true (cups 9)⟩ ∧
    computation upperA=⟨readTable false false FlagDiskDrawing.theta,readTable false true FlagDiskDrawing.theta⟩ := by
  simp only [readTable,show cut false=13 from rfl,lowA,highA,weights.1]
  native_decide

theorem lengths_and_shapes :
    coxeterLength lowerA=12 ∧ coxeterLength upperA=30 ∧
    (readTable false false FlagDiskDrawing.theta).map List.length=[6,6,1] ∧
    (readTable true false (cups 9)).map List.length=[5,4,4] ∧
    (readTable true false FlagDiskDrawing.theta).map List.length=[7,5,1] := by
  simp only [readTable,show cut false=13 from rfl,show cut true=14 from rfl,highA,highB,lowB,weights.1,weights.2]
  native_decide

end MuThree.Application.FlagThetaCuts
