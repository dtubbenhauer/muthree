import Applications.FlagKwon
import MuThree.FlagLabelsAligned

/-! The number of native Kwon intervals through the central sink is
derived from the unstandardized insertion, and agrees with the signed
flag dimension before either partial-flag permutation is constructed. -/
namespace MuThree.Application.FlagTableSize
open FlagKwon FlagKwonCoordinates DualRSK MuThree.FlagLabels WebMu.Revised.RSKBumping

private theorem row_size (a : ℕ) (row : List ℕ) :
    (weakRow a row).1.length+(weakRow a row).2.toList.length=row.length+1 := by
  induction row with
  | nil => rfl
  | cons b bs ih =>
    simp only [weakRow,List.length_cons]
    split_ifs <;> simp_all [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem insert_size (a : ℕ) (T : List (List ℕ)) :
    (weakInsert a T).1.flatten.length=T.flatten.length+1 := by
  induction T generalizing a with
  | nil => rfl
  | cons row rest ih =>
    have one:=row_size a row
    generalize hw:weakRow a row=out at one ⊢
    obtain ⟨row',b⟩:=out
    cases b with
    | none => simp [weakInsert,hw] at one ⊢;omega
    | some b =>
      have step:=ih b
      simp only [weakInsert,hw,List.length_cons,List.flatten_cons,List.length_append,Option.toList_some,List.length_nil] at one ⊢
      omega

private theorem trace_size (w : List (ℕ×ℕ)) (s : State) :
    (weakTrace w s).p.flatten.length=w.length+s.p.flatten.length := by
  induction w generalizing s with
  | nil => simp [weakTrace]
  | cons a as ih =>
    simp only [weakTrace,List.length_cons,ih,insert_size]
    omega

theorem native_size {r d : ℕ} {T : Rectangle r d} (N : Native T) :
    N.copies.length=(lowTable r T.cols).flatten.length := by
  classical
  let cmp:=fun a b : ℕ×ℕ=>decide (nativeOrder a b)
  let w:=N.copies.mergeSort cmp
  have trans : ∀ a b c : ℕ×ℕ,cmp a b → cmp b c → cmp a c := by
    intro a b c
    simp only [cmp,decide_eq_true_eq,nativeOrder];omega
  have total : ∀ a b : ℕ×ℕ,cmp a b || cmp b a := by
    intro a b
    simp only [Bool.or_eq_true,cmp,decide_eq_true_eq,nativeOrder];omega
  have ord : w.Pairwise nativeOrder := (List.sorted_mergeSort trans total N.copies).imp (fun e=>of_decide_eq_true e)
  have input := N.insertion w ord (List.mergeSort_perm _ _)
  have count:=trace_size w empty
  change (nativeTrace w).p.flatten.length=_ at count
  rw [input] at count
  simpa [w,empty] using count.symm

private theorem tally (c : List ℕ) (nd : c.Nodup) (js : List ℕ) :
    (js.filter (fun j=>j∉c)).length+(js.map c.count).sum=js.length := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    by_cases h:j∈c <;> simp [h,List.Nodup.count nd] at ih ⊢ <;> omega

private theorem across (cs : List (List ℕ)) (nd : ∀c∈cs,c.Nodup) (r : ℕ) :
    (cs.map (fun c=>(missing r c).length)).sum+((List.range' 1 r).map cs.flatten.count).sum=cs.length*r := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have one:=tally c (nd _ (by simp)) (List.range' 1 r)
    have tail:=ih (fun c h=>nd c (by simp [h]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,List.flatten_cons,List.count_append,List.sum_map_add,Nat.succ_mul]
    change (missing r c).length+_+_=_ 
    simp only [List.length_range'] at one
    unfold missing at *
    omega

private theorem remove_empty (cs : List (List ℕ)) :
    (cs.filter (fun c=>!c.isEmpty)).flatten=cs.flatten := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases c <;> simp [ih]

theorem count {r d : ℕ} {T : Rectangle r d} (N : Native T) :
    N.copies.length+((List.range' 1 r).map T.cols.flatten.count).sum=d*r := by
  rw [native_size,lowTable,remove_empty,List.length_flatten,List.map_map,List.map_reverse,List.sum_reverse]
  exact (across T.cols (fun c h=>(T.order c h).nodup) r).trans (congrArg (fun n=>n*r) T.width)

/-- A content declaration is attached to the original signed tableau,
whose slots are numbered 1,...,2r. -/
def Content {r d : ℕ} (T : Rectangle r d) (ν : List ℕ) : Prop :=
  ∀i : Fin (2*r),T.cols.flatten.count (i.val+1)=ν[i.val]?.getD 0

def flagSize (r : ℕ) (ν : List ℕ) := 3*r-(ν.take r).sum

theorem from_content {r : ℕ} (T : Rectangle r 3) (N : Native T) (ν : List ℕ)
    (hr : ν.length=2*r) (content : Content T ν) : N.copies.length=flagSize r ν := by
  have each : (List.range' 1 r).map T.cols.flatten.count=ν.take r := by
    apply List.ext_getElem
    · simp [hr]; omega
    · intro i hi hj
      simp only [List.length_map,List.length_range'] at hi
      have h:=content ⟨i,by omega⟩
      have hlen : i<ν.length:=by omega
      simp only [List.getElem?_eq_getElem hlen,Option.getD_some] at h
      simpa [List.getElem_range',Nat.add_comm] using h
  have total:=count N
  rw [each] at total
  unfold flagSize
  omega

theorem signed_size {r : ℕ} (T : Rectangle r 3) (N : Native T) (bs : List Bool)
    (hr : r=bs.length) (content : Content T (weights bs)) :
    N.copies.length=dimension bs := by
  subst r
  exact from_content T N _ (total_weights bs).1 content

end MuThree.Application.FlagTableSize
