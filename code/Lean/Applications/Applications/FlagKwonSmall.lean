import Applications.FlagKwon

/-! The rectangular shape at the endpoints of Kwon's cut parameter.
For height zero the data are empty; in height one there is one crossing
root, and every entry 2 contributes one copy. No assertion in the
interior-cut theorem of Kwon is used for these cases. -/
namespace MuThree.Application.FlagKwon
open FlagKwonCoordinates DualRSK WebMu.Revised.RSKBumping

private theorem const_insert (a : ℕ) (k : ℕ) :
    weakInsert a (List.replicate k [a]) = (List.replicate (k+1) [a],k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ,weakInsert,weakRow,le_refl,if_true] at ih ⊢
    rw [ih]

private theorem const_record (a : ℕ) (k : ℕ) :
    record k a (List.replicate k [a])=List.replicate (k+1) [a] := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ,record,ih]

private theorem repeat_trace (l k : ℕ) (a b : ℕ) :
    weakTrace (List.replicate l (a,b)) ⟨List.replicate k [a],List.replicate k [b]⟩ =
      ⟨List.replicate (l+k) [a],List.replicate (l+k) [b]⟩ := by
  induction l generalizing k with
  | zero => simp [weakTrace]
  | succ l ih =>
    simp only [List.replicate_succ,weakTrace,const_insert,const_record]
    rw [show l.succ+k=l+(k+1) by omega]
    exact ih (k+1)

private theorem columns_one (cols : List (List ℕ)) (small : ∀c∈cols,c=[1] ∨ c=[2]) :
    lowTable 1 cols=List.replicate (cols.count [2]) [1] ∧
    highTable 1 cols=List.replicate (cols.count [2]) [2] := by
  induction cols using List.reverseRecOn with
  | nil => simp [lowTable,highTable]
  | append_singleton xs c ih =>
    obtain ⟨low,hi⟩:=ih (fun z hz=>small z (by simp [hz]))
    rcases small c (by simp) with rfl|rfl
    · simpa [lowTable,highTable,missing,upper,List.range'_succ,List.count_append] using And.intro low hi
    · simpa [lowTable,highTable,missing,upper,List.range'_succ,List.count_append,List.replicate_succ] using And.intro low hi

private theorem height_one {d : ℕ} (T : Rectangle 1 d) (c) (hc : c∈T.cols) : c=[1] ∨ c=[2] := by
  obtain ⟨x,rfl⟩:=List.length_eq_one_iff.mp (T.height c hc)
  have e := T.alphabet [x] hc x (by simp)
  rcases (by omega : x=1 ∨ x=2) with rfl|rfl <;> simp

def native_one {d : ℕ} (T : Rectangle 1 d) : Native T where
  copies:=List.replicate (T.cols.count [2]) (1,2)
  endpoints z hz:=by obtain rfl: z=(1,2):=List.eq_of_mem_replicate hz; decide
  insertion word _ perm:=by
    have eqn : word=List.replicate (T.cols.count [2]) (1,2) := by
      apply List.eq_replicate_iff.mpr
      exact ⟨by simpa using perm.length_eq,fun z hz=>List.eq_of_mem_replicate (perm.mem_iff.mp hz)⟩
    rw [eqn]
    obtain ⟨l,h⟩:=columns_one T.cols (height_one T)
    rw [l,h]
    simpa only [nativeTrace,empty,List.replicate_zero,Nat.add_zero] using repeat_trace (T.cols.count [2]) 0 1 2

def native_zero {d : ℕ} (T : Rectangle 0 d) : Native T where
  copies:=[]
  endpoints z hz:=by simp at hz
  insertion word _ perm:=by
    have eqn : word=[]:=List.Perm.eq_nil perm
    have emptyRows (cols : List (List ℕ)) :
        (cols.map (fun _=> ([] : List ℕ))).filter (fun row=>!row.isEmpty)=[] := by
      induction cols <;> simp_all
    simpa [eqn,nativeTrace,weakTrace,empty,lowTable,highTable,upper,missing,emptyRows]

end MuThree.Application.FlagKwon
