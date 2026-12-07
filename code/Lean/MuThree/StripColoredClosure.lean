import MuThree.StripColoredWords

/-! The first three coefficients of the full squared-coordinate polynomial
over colored free words of the all-top chain. -/
namespace MuThree.StripMass.ColoredWords
open MuThree.StripMass.Norm MuThree.StripMoments MuThree.StripMass.LocalMoments MuThree.StripMass.Rows
open MuThree.StripMass.Circuits

def capIndex (t : Entry) : Option (Fin 729 × Nat × Int) :=
  let j:=t.1.2.1
  let e:=t.1.2.2
  if h : j<729 ∧ 0≤e then some (⟨j,h.1⟩,e.toNat,t.2) else none

def capValue (t : Entry) (x : Column) (d : Fin 3) : Int :=
  let j:=t.1.2.1
  let e:=t.1.2.2
  if h : j<729 ∧ 0≤e ∧ e≤d.val then t.2*x (⟨j,h.1⟩,⟨d.val-e.toNat,by omega⟩) else 0

def closedJet (h : Hist) (x : Column) : Jet := ⟨closeWith h 0 x,closeWith h 1 x,closeWith h 2 x⟩

private theorem cap_same (j : Nat) (e a : Int) (x : Column) (good : j<729 ∧ 0≤e) (d : Fin 3) :
    capValue ((0,j,e),a) x d=contribution ⟨j,good.1⟩ e.toNat a x d := by
  by_cases hd : e≤d.val
  · simp [capValue,contribution,good.1,good.2,hd,show e.toNat≤d.val by omega]
  · simp [capValue,contribution,good.1,good.2,hd,show ¬e.toNat≤d.val by omega]

theorem cap_operator (h : Hist) (x : Column) :
    closedJet h x=operator ((ordered h).filterMap capIndex) x := by
  let l:=ordered h
  change (⟨(l.map (fun t => capValue t x 0)).sum,(l.map (fun t => capValue t x 1)).sum,
    (l.map (fun t => capValue t x 2)).sum⟩:Jet)=_
  change _ = operator (l.filterMap capIndex) x
  generalize l=ls
  induction ls with
  | nil => rfl
  | cons t ls ih =>
    obtain ⟨⟨i,j,e⟩,a⟩ := t
    simp only [List.map_cons,List.sum_cons,List.filterMap_cons]
    change plus ⟨capValue ((0,j,e),a) x 0,capValue ((0,j,e),a) x 1,capValue ((0,j,e),a) x 2⟩
      ⟨(ls.map (fun t => capValue t x 0)).sum,(ls.map (fun t => capValue t x 1)).sum,
        (ls.map (fun t => capValue t x 2)).sum⟩=_
    rw [ih]
    by_cases good : j<729 ∧ 0≤e
    · simp only [capIndex,dif_pos good,cap_same j e a x good]
      rw [contribution_jet]; rfl
    · have z (d : Fin 3) : capValue ((0,j,e),a) x d=0 := by simp [capValue,show ¬(j<729 ∧ 0≤e ∧ e≤d.val) by omega]
      simp [capIndex,good,z,plus]

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem actual_left_row : ((ordered leftH).filterMap capIndex).reverse=(rowsOf leftH)[0]! := by native_decide

theorem cap_is_row (x : Column) : closedJet leftH x=columnJet (applyRows (rowsOf leftH) x) 0 := by
  rw [cap_operator,apply_rows_jet]
  change operator _ x=operator (rowsOf leftH)[(0:Nat)]! x
  rw [←actual_left_row]
  exact perm_sum _ (List.reverse_perm _).symm

def chain (n : Nat) := layer leftCap::pieces n

theorem closed_square (n : Nat) :
    mixed states boundaryState boundaryState (chain n) 0 0=closedJet leftH (it n r) := by
  rw [chain,mixed,cap_is_row,rows_are_matrix_product,pair_sum]
  simp only [square_suffix]
  apply sum_eq; intro i _; apply sum_eq; intro j _
  exact congrArg (fun t => prod t (columnJet (it n r) (pair i j))) (gram leftCap (bounded_fragments .left) 0 0 i j)

def squaredWordSum (n : Nat) := sum (words (chain n)) (fun w =>
  prod (MuThree.StripMoments.coordinate states false boundaryState (chain n) w 0)
    (MuThree.StripMoments.coordinate states true boundaryState (chain n) w 0))

theorem all_colored_word_squares (n : Nat) :
    (squaredWordSum n).constant=2 ∧ (squaredWordSum n).quadratic=169*3^n+19*((n:Int)+2)+2 := by
  unfold squaredWordSum
  rw [mixed_is_word_sum,closed_square]
  exact all_top_norm n

end MuThree.StripMass.ColoredWords
