import MuThree.StripForkDistribution

/-! Finite support certificates for the lexicographic comparison of the
clockwise word with every physical spider coordinate. -/
set_option Elab.async false
namespace MuThree.StripMass.UpperLabel
open WebMu WebMu.Laurent WebMu.Revised WebMu.Revised.Algebra WebMu.Revised.Bar
open MuThree.StripMass.Circuits

def allowed (first : Bool) : List Nat :=
  if first then [0,3,9,12] else [0,1,3,4,9,10,12,13]
def win (first : Bool) : Nat := if first then 12 else 13
def leftTopWord : WebMu.Word := [0,0,0,0,1]
def cellTopWord (first : Bool) : WebMu.Word := if first then [1,1,0,1] else [0,1,0,1]
def cellBottomWord : WebMu.Word := [2,2]
def leftBottomWord : WebMu.Word := [2,2,2]
def closing (first : Bool) : WebMu.Word := cellTopWord first++[0,1,1,2,2,2]

def candidateTail (first : Bool) : Nat→WebMu.Word
  | 0 => closing first
  | n+1 => cellTopWord first ++ (candidateTail false n ++ cellBottomWord)
def candidate (k : Nat) := leftTopWord ++ (candidateTail true k ++ leftBottomWord)

private def seamCode (w : WebMu.Word) := encode (w.reverse.map (2-·))
private theorem seamCode_val : ∀ j : Fin 27, seamCode (seamInput cellData j)=j.val := by decide

private def rule (pre : WebMu.Word) (first : Bool) (best : Nat) (bot : WebMu.Word)
    (i : Nat) (w : WebMu.Word) : Bool :=
  let p:=w.take pre.length
  let m:=(w.drop pre.length).take 3
  let v:=(w.drop pre.length).drop 3
  let j:=seamCode m
  decide (pre<p ∨ (p=pre ∧ j∈allowed first ∧ (j=win first → i=best ∧ v=bot)))

private def termRule (p : WebMu.Word) (best i : Nat) (w : WebMu.Word) :=
  decide (p<w ∨ (p=w ∧ i=best))

private def checkMap (m : Tensor) (rule : WebMu.Word→Bool) :=
  m.toList.all (fun (w,l)=>l.isEmpty || rule w)
private theorem readRule (m : Tensor) (g : WebMu.Word→Bool) (h : checkMap m g=true) (w : WebMu.Word)
    (nz : ofList (m.getD w [])≠0) : g w=true := by
  cases e : m[w]? with
  | none => simp only [Std.HashMap.getD_eq_getD_getElem?,e,Option.getD_none,ofList_empty,ne_self_iff_false] at nz
  | some p =>
    have v:=List.all_eq_true.mp h (w,p) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr e)
    have ne : p≠[] := by rintro rfl; simp only [Std.HashMap.getD_eq_getD_getElem?,e,Option.getD_some,ofList_empty,ne_self_iff_false] at nz
    simpa [ne] using v

private def leftTest := checkMap (evalSparse (web leftData) []) (rule leftTopWord true 0 leftBottomWord 0)
private def centerTest (b : Bool) := (allowed b).all (fun i=>
  checkMap (evalSparse (web cellData) (seamInput cellData i)) (rule (cellTopWord b) false (win b) cellBottomWord i))
private def rightTest (b : Bool) := (allowed b).all (fun i=>
  checkMap (evalSparse (web rightData) (seamInput cellData i)) (termRule (closing b) (win b) i))
set_option maxRecDepth 100000 in
private theorem testL : leftTest=true := by native_decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkCs : centerTest false=true ∧ centerTest true=true := by native_decide
private theorem testC (b : Bool) : centerTest b=true := by cases b; exact checkCs.1; exact checkCs.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkRs : rightTest false=true ∧ rightTest true=true := by native_decide
private theorem testR (b : Bool) : rightTest b=true := by cases b; exact checkRs.1; exact checkRs.2

private theorem typed_rule (pre : WebMu.Word) (f : Bool) (best : Nat) (bot : WebMu.Word)
    (i : Nat) (p v : WebMu.Word) (j : Fin 27) (len : p.length=pre.length)
    (pass : rule pre f best bot i (p++(seamInput cellData j++v))=true) :
    pre<p ∨ (p=pre ∧ j.val∈allowed f ∧ (j.val=win f → i=best ∧ v=bot)) := by
  have L : (seamInput cellData j).length=3 := ((Bar.validWord_iff _ _).mp (valid_seam j)).1
  simpa only [rule,List.take_left' len,List.drop_left' len,List.take_left' L,List.drop_left' L,seamCode_val,decide_eq_true_eq] using pass

theorem left_rule (p v : WebMu.Word) (j : Fin 27) (len : p.length=5)
    (nz : Circuits.coordinate (web leftData) [] (p++(seamInput cellData j++v))≠0) :
    leftTopWord<p ∨ (p=leftTopWord ∧ j.val∈allowed true ∧ (j.val=win true → v=leftBottomWord)) := by
  have op:=typed_rule leftTopWord true 0 leftBottomWord 0 p v j len
    (readRule _ _ testL _ nz)
  simpa using op

theorem cell_rule (b : Bool) (i j : Fin 27) (hi : i.val∈allowed b) (p v : WebMu.Word) (len : p.length=4)
    (nz : Circuits.coordinate (web cellData) (seamInput cellData i) (p++(seamInput cellData j++v))≠0) :
    cellTopWord b<p ∨ (p=cellTopWord b ∧ j.val∈allowed false ∧ (j.val=win false → i.val=win b ∧ v=cellBottomWord)) := by
  have L : p.length=(cellTopWord b).length := by cases b <;> exact len
  exact typed_rule _ _ _ _ _ _ _ _ L (readRule _ _ (List.all_eq_true.mp (testC b) i.val hi) _ nz)

theorem right_rule (b : Bool) (i : Fin 27) (hi : i.val∈allowed b) (w : WebMu.Word)
    (nz : Circuits.coordinate (web rightData) (seamInput cellData i) w≠0) :
    closing b<w ∨ (closing b=w ∧ i.val=win b) :=
  of_decide_eq_true (readRule _ _ (List.all_eq_true.mp (testR b) i.val hi) _ nz)

private def exactRead (d : Diagram) (u w : WebMu.Word) := (evalSparse (web d) u).getD w [] == [(0,1)]
private theorem leftExact :
    exactRead leftData [] (leftTopWord++(seamInput cellData (win true)++leftBottomWord))=true := by native_decide
private theorem cellExact (b : Bool) : exactRead cellData (seamInput cellData (win b))
    (cellTopWord b++(seamInput cellData (win false)++cellBottomWord))=true := by cases b <;> native_decide
private theorem rightExact (b : Bool) : exactRead rightData (seamInput cellData (win b)) (closing b)=true := by cases b <;> native_decide

theorem left_value : Circuits.coordinate (web leftData) [] (leftTopWord++(seamInput cellData (win true)++leftBottomWord))=1 :=
  congrArg ofList (eq_of_beq leftExact)
theorem cell_value (b : Bool) : Circuits.coordinate (web cellData) (seamInput cellData (win b))
    (cellTopWord b++(seamInput cellData (win false)++cellBottomWord))=1 :=
  congrArg ofList (eq_of_beq (cellExact b))
theorem right_value (b : Bool) : Circuits.coordinate (web rightData) (seamInput cellData (win b)) (closing b)=1 :=
  congrArg ofList (eq_of_beq (rightExact b))

end MuThree.StripMass.UpperLabel
