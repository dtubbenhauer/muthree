import MuThree.StripSummedPieces

/-! The independent row-count of Appendix C is the sum of the linear
coefficients of all individually specified colored exterior words. -/
set_option Elab.async false
set_option maxRecDepth 20000
namespace MuThree.StripMass.ColoredWords
open MuThree.StripMass.LocalMoments MuThree.StripMoments MuThree.StripMass.Circuits MuThree.StripMass.Rows

attribute [local irreducible] Norm.byBoundary transfer Norm.product Matching.mixedTransfer

private theorem constant_sum {α : Type} (xs : List α) (f : α→Jet) :
    (sum xs f).constant=(xs.map (fun i => (f i).constant)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [sum,plus,List.map_cons,List.sum_cons,ih]

private theorem linear_sum {α : Type} (xs : List α) (f : α→Jet) :
    (sum xs f).linear=(xs.map (fun i => (f i).linear)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [sum,plus,List.map_cons,List.sum_cons,ih]

private theorem split_sum {α : Type} (xs : List α) (f g : α→Int) :
    (xs.map (fun i => f i+g i)).sum=(xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem dot_terminal (f : Fin 27→Jet) : sum states (fun j => prod (f j) (boundaryState j))=f 0 := by
  have pick (j : Fin 27) : prod (f j) (boundaryState j)=if j=0 then f j else zero := by
    by_cases e : j=0 <;> simp [e,boundaryState,prod,one,zero]
  rw [funext pick,delta_sum states (ranges_distinct _) 0,
    if_pos (show (0:Fin 27)∈states from List.mem_ofFn.mpr ⟨0,rfl⟩)]

private theorem last_local (i : Fin 27) :
    linearMass states boundaryState [layer rightCap] i =
      shiftedRead rightHistogram i 0 (matrixGain rightCap i 0) := by
  let row := fun j : Fin 27 => sum (layer rightCap).alphabet (fun z => entryJet rightCap z i j)
  change sum states (fun j => prod (row j) (boundaryState j))=_
  exact (dot_terminal row).trans (local_sums .right i 0 i.isLt (by decide)).1

private theorem first_suffix (n : Nat) (i : Fin 27) :
    (linearMass states boundaryState (pieces n) i).constant=(suffix n).1 i ∧
    (linearMass states boundaryState (pieces n) i).linear=(suffix n).2 i := by
  induction n generalizing i with
  | zero =>
    change (linearMass states boundaryState [layer rightCap] i).constant=_ ∧
      (linearMass states boundaryState [layer rightCap] i).linear=_
    rw [last_local]
    change rightHistogram.getD (i.val,0,0-(potential i-0)) 0=rightHistogram.getD (i.val,0,0-potential i) 0 ∧
      rightHistogram.getD (i.val,0,1-(potential i-0)) 0=rightHistogram.getD (i.val,0,1-potential i) 0
    simp
  | succ n ih =>
    let v:=fun j => linearMass states boundaryState (pieces n) j
    let m:=fun j => sum (layer middleCell).alphabet (fun z => (layer middleCell).first z i j)
    have c (j : Fin 27) : (m j).constant=middle 0 i j ∧ (m j).linear=middle 1 i j := by
      have eq : m j = shiftedRead midHistogram i j (matrixGain middleCell i j) :=
        (local_sums .cell i j i.isLt j.isLt).1
      rw [eq]; simp only [shiftedRead,matrixGain,middle]
      change midHistogram.getD (i.val,j.val,0-(potential i-potential j)) 0 =
        midHistogram.getD (i.val,j.val,0+potential j-potential i) 0 ∧
        midHistogram.getD (i.val,j.val,1-(potential i-potential j)) 0 =
        midHistogram.getD (i.val,j.val,1+potential j-potential i) 0
      rw [show 0-(potential i-potential j)=0+potential j-potential i by omega,
        show 1-(potential i-potential j)=1+potential j-potential i by omega]; exact ⟨rfl,rfl⟩
    change (sum states (fun j => prod (m j) (v j))).constant=_ ∧
      (sum states (fun j => prod (m j) (v j))).linear=_
    rw [constant_sum,linear_sum]
    have hc (j : Fin 27) : (prod (m j) (v j)).constant=middle 0 i j*(suffix n).1 j := by
      change (m j).1*(v j).1=_; rw [(c j).1,(ih j).1]
    have hl (j : Fin 27) : (prod (m j) (v j)).linear=
        middle 0 i j*(suffix n).2 j+middle 1 i j*(suffix n).1 j := by
      change (m j).1*(v j).2+(m j).2*(v j).1=_; rw [(c j).1,(c j).2,(ih j).1,(ih j).2]
    rw [funext hc,funext hl,split_sum]
    exact ⟨rfl,rfl⟩

theorem first_from_words (n : Nat) :
    let t:=sum (words (chain n)) (fun w => MuThree.StripMoments.coordinate states false boundaryState (chain n) w 0)
    t.constant=2 ∧ t.linear=169*3^n+9*((n:Int)+2)-2 := by
  dsimp only
  rw [linear_is_word_sum,chain,linearMass,constant_sum,linear_sum]
  let v:=fun j => linearMass states boundaryState (pieces n) j
  let m:=fun j => sum (layer leftCap).alphabet (fun z => (layer leftCap).first z 0 j)
  have data (j : Fin 27) : (m j).constant=left 0 j ∧ (m j).linear=left 1 j := by
    have eq : m j=shiftedRead leftHistogram 0 j (matrixGain leftCap 0 j) := (local_sums .left 0 j (by decide) j.isLt).1
    rw [eq]; change leftHistogram.getD (0,j.val,0-(0-potential j)) 0=leftHistogram.getD (0,j.val,0+potential j) 0 ∧
      leftHistogram.getD (0,j.val,1-(0-potential j)) 0=leftHistogram.getD (0,j.val,1+potential j) 0
    simp
  have hc (j : Fin 27) : (prod (m j) (v j)).constant=left 0 j*(suffix n).1 j := by
    change (m j).1*(v j).1=_; rw [(data j).1,(first_suffix n j).1]
  have hl (j : Fin 27) : (prod (m j) (v j)).linear=
      left 1 j*(suffix n).1 j+left 0 j*(suffix n).2 j := by
    change (m j).1*(v j).2+(m j).2*(v j).1=_
    rw [(data j).1,(data j).2,(first_suffix n j).1,(first_suffix n j).2,Int.add_comm]
  change (states.map (fun j => (prod (m j) (v j)).constant)).sum=_ ∧
    (states.map (fun j => (prod (m j) (v j)).linear)).sum=_
  rw [funext hc,funext hl,split_sum]
  exact all_top_first_moment n

end MuThree.StripMass.ColoredWords
