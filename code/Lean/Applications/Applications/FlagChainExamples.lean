import Applications.FlagAxialTable
import MuThree.OrdinaryContinuant
import MuThree.OrdinaryAxialIncidence

/-! The two large numerical examples on pp. 3–4 and 26–27. The census on
the left counts actual axial edge orientations. Only its proved transfer
formula is evaluated at these sizes. -/
namespace MuThree.Application.FlagChainExamples
open MuThree.Ladder MuThree.Ladder.Axial

def middle17 : List Bool := "BTBTBTTBTTBTBT".toList.map (·=='T')

theorem seventeen :
    middle17.foldl rung (initial true)=(773,1263) ∧ (roster true middle17 false).length=3299 ∧
    Nat.Prime 3299 ∧ 3299*Nat.choose 81 2=10688760 ∧ Nat.choose 81 2=3240 := by
  rw [(degree_count true middle17 false).2.2]
  native_decide

theorem forty_five :
    (roster true (alternating 42) false).length=2971215073 ∧ fib 47=2971215073 ∧
    Nat.Prime 2971215073 ∧ 3*138/2=207 ∧ 3*46+5=143 ∧
    ((List.range' 1 413).map (fun i=>3*min i 138-i)).sum=57132 := by
  have count : value true (alternating 42) false=2971215073 := by decide
  have f : fib 47=value true (alternating 42) false := (maximum_attained 42).symm
  rw [(degree_count true (alternating 42) false).2.2]
  exact ⟨count,f.trans count,by native_decide,by decide,by decide,by native_decide⟩

theorem continued_fraction :
    (fraction (2::(List.replicate 42 1++[2]))).1=2971215073 ∧
    (2::(List.replicate 42 1++[2])).sum-1=45 := by native_decide

open WebMu.Revised.RSKBumping WebMu.Revised.Family FlagAxialTable
private def ms := "TBTBTBTTBTTBTBTB".toList.map (·=='T')
private def lower : List ℕ := [3, 2, 1, 6, 5, 4, 9, 8, 7, 12, 11, 10, 15, 14, 13, 18, 17, 16, 21, 20, 19, 24, 23, 22, 27, 26, 25, 30, 29, 28, 33, 32, 31, 36, 35, 34, 39, 38, 37, 42, 41, 40, 45, 44, 43, 48, 47, 46, 51, 50, 49, 54, 53, 52, 57, 56, 55, 60, 59, 58, 63, 62, 61, 66, 65, 64, 69, 68, 67, 72, 71, 70, 75, 74, 73, 78, 77, 76, 81, 80, 79]
private def upper : List ℕ := [6, 8, 2, 12, 3, 4, 15, 5, 9, 10, 17, 1, 21, 11, 13, 24, 14, 18, 19, 26, 7, 30, 20, 22, 33, 23, 27, 28, 35, 16, 39, 29, 31, 41, 32, 36, 45, 37, 38, 42, 48, 25, 50, 43, 44, 54, 46, 47, 56, 51, 52, 53, 60, 34, 63, 57, 58, 65, 59, 61, 62, 69, 40, 72, 66, 67, 74, 68, 70, 71, 78, 49, 81, 75, 76, 77, 79, 55, 80, 64, 73]

/-- The first aligned gap in the figure is the initial sector of the
axial model, read in reverse cyclic order. The preceding physical leg
supplies the next sign in this direction. -/
def example17 : Bool := Id.run do
  let M:=model ms
  let T:=disk M
  let m:=T.roster.size
  let dep:=distances T T.roster[0]!
  let ws:=(List.range m).map (fun j=>if M.neg[T.roster[m-1-j]!]! then 2 else 1)
  let hi:=(List.range (m+1)).map (fun j=>(dep[T.roster[(m-j%m)%m]!]!:ℤ))
  let lo:=(List.range (m+1)).map (fun j=>((j%2:ℕ):ℤ))
  let read:=FlagBinaryExamples.localTable (m/2) ws
  return chartOK ms M T && checkDistances T && m=108 &&
    computation lower=⟨read lo false,read lo true⟩ && computation upper=⟨read hi false,read hi true⟩ &&
    upper.length=81 && coxeterLength lower=81 && coxeterLength upper=283 &&
    (computation upper).p.map List.length=[45,26,10]

theorem first_aligned : example17=true := by native_decide

end MuThree.Application.FlagChainExamples
