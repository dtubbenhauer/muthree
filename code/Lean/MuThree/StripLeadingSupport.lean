import MuThree.StripLeadingLocal

/-! Induction on the number of flowers for the minimum clockwise signed
tensor word. Prefix ties keep an explicit finite set of seam states. -/
set_option Elab.async false
namespace MuThree.StripMass.UpperLabel
open WebMu WebMu.Laurent WebMu.Revised WebMu.Revised.Algebra WebMu.Revised.Bar
open MuThree.StripMass.Circuits MuThree.StripMass.ColoredWords

theorem word_irrefl (u : WebMu.Word) : ¬u<u := List.lex_irrefl Nat.lt_irrefl u

theorem prefix_strict {p q : WebMu.Word} (he : p.length=q.length) (h : p<q) (x y : WebMu.Word) :
    p++x<q++y := by
  induction p generalizing q with
  | nil => have : q=[] := List.length_eq_zero_iff.mp he.symm; subst q; exact False.elim (word_irrefl [] h)
  | cons a p ih =>
    cases q with
    | nil => simp at he
    | cons b q =>
      rw [List.cons_lt_cons_iff] at h
      change a::(p++x)<b::(q++y)
      apply List.cons_lt_cons_iff.mpr
      rcases h with h|⟨rfl,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨rfl,ih (by simpa using he) h⟩

private theorem fixed_prefix (p x y : WebMu.Word) (h : x<y) : p++x<p++y := by
  induction p with
  | nil => exact h
  | cons a p ih => exact List.Lex.cons ih

private theorem pieces_equal (p h w c v t : WebMu.Word) (lp : p.length=h.length)
    (lc : w.length=c.length) (all : p++(w++v)=h++(c++t)) : p=h ∧ w=c ∧ v=t := by
  have eqP:=congrArg (List.take h.length) all
  simp only [List.take_left' lp,List.take_left] at eqP
  subst p
  have eqW:=List.append_cancel_left all
  have mid:=congrArg (List.take c.length) eqW
  simp only [List.take_left' lc,List.take_left] at mid
  subst w
  exact ⟨rfl,rfl,List.append_cancel_left eqW⟩

private theorem win_bound (b : Bool) : win b<27 := by cases b <;> decide
def chosen (b : Bool) : Fin 27 := ⟨win b,win_bound b⟩
private theorem chosen_in (b : Bool) : (chosen b).val∈allowed b := by cases b <;> decide

/-- If the complete output lies at or below the candidate, all surviving
summands must use the unique winning state. -/
private theorem glue_minimum (b : Bool) (p ref w center v bot : WebMu.Word)
    (lp : p.length=ref.length) (lw : w.length=center.length) (headWins : Prop) [Decidable headWins]
    (before : p++(w++v)≤ref++(center++bot)) (inside outside : Fin 27 → Poly)
    (lower : ∀ j : Fin 27,j.val∈allowed b → w≤center → inside j = if w=center ∧ j.val=win b then 1 else 0)
    (outer : ∀ j : Fin 27,outside j≠0 → ref<p ∨ (p=ref ∧ j.val∈allowed b ∧ (j.val=win b → headWins ∧ v=bot)))
    (value : p=ref → v=bot → headWins → outside (chosen b)=1) :
    total states (fun j=>inside j*outside j)=if p++(w++v)=ref++(center++bot) ∧ headWins then 1 else 0 := by
  let good:=p++(w++v)=ref++(center++bot) ∧ headWins
  have only (j : Fin 27) (nz : inside j*outside j≠0) : good ∧ j=chosen b := by
    have og : outside j≠0 := fun z=>nz (by rw [z,poly_mul_zero])
    have ig : inside j≠0 := fun z=>nz (by rw [z,poly_zero_mul])
    rcases outer j og with less|⟨pp,ja,botRule⟩
    · exact False.elim (before (prefix_strict lp.symm less _ _))
    · subst p
      have le : w≤center := by
        intro gt
        exact before (fixed_prefix ref _ _ (prefix_strict lw.symm gt _ _))
      have cast:=lower j ja le
      by_cases m : w=center ∧ j.val=win b
      · obtain ⟨eqW,jj⟩:=m
        obtain ⟨hg,vb⟩:=botRule jj
        exact ⟨⟨by rw [eqW,vb],hg⟩,Fin.ext jj⟩
      · rw [cast,if_neg m] at ig; exact False.elim (ig rfl)
  by_cases yes : good
  · have c:=pieces_equal _ _ _ _ _ _ lp lw yes.1
    have ok:=value c.1 c.2.2 yes.2
    have inner:=lower (chosen b) (chosen_in b) (by rw [c.2.1]; exact word_irrefl center)
    rw [if_pos ⟨c.2.1,rfl⟩] at inner
    change total _ _=if good then 1 else 0
    rw [if_pos yes]
    have select (j : Fin 27) : inside j*outside j=if j=chosen b then 1 else 0 := by
      by_cases ej : j=chosen b
      · subst j;rw [inner,ok,poly_one_mul,if_pos rfl]
      · rw [if_neg ej];exact Classical.byContradiction (fun nz=>ej (only _ nz).2)
    have nd : states.Nodup := Rows.ranges_distinct _
    rw [funext select,total_delta states nd,if_pos (show chosen b∈states from List.mem_ofFn.mpr ⟨chosen b,rfl⟩)]
  · change total _ _=if good then 1 else 0
    rw [if_neg yes]
    exact total_eq_zero_of_each _ _ (fun j _=>Classical.byContradiction (fun nz=>yes (only j nz).1))

theorem tail_valid_candidate (b : Bool) (k : Nat) : validWord (inside k).length (candidateTail b k)=true := by
  induction k generalizing b with
  | zero => cases b <;> decide
  | succ k ih =>
    have top : validWord 4 (cellTopWord b)=true := by cases b <;> decide
    change validWord (midTop++(inside k++midBottom)).length (cellTopWord b++(candidateTail false k++cellBottomWord))=true
    simpa only [List.length_append] using (validWord_append_local (n:=4) (m:=(inside k).length+2) top
      (validWord_append_local (n:=(inside k).length) (m:=2) (ih false) (by decide : validWord 2 cellBottomWord=true)))
theorem candidate_valid (k : Nat) : validWord (boundary k).length (candidate k)=true := by
  simpa only [boundary,candidate,List.length_append] using (validWord_append_local (n:=5) (m:=(inside k).length+3)
    (by decide : validWord 5 leftTopWord=true) (validWord_append_local (n:=(inside k).length) (m:=3)
      (tail_valid_candidate true k) (by decide : validWord 3 leftBottomWord=true)))

theorem tail_leading (R : BarReferences) (A : AtomicCoordinates R) (k : Nat) (b : Bool) (i : Fin 27)
    (hi : i.val∈allowed b) (w : WebMu.Word) (hw : validWord (inside k).length w=true)
    (le : w≤candidateTail b k) :
    Circuits.coordinate (signedTail k) (seamInput cellData i) w=
      if w=candidateTail b k ∧ i.val=win b then 1 else 0 := by
  induction k generalizing b i w with
  | zero =>
    change Circuits.coordinate (web rightData) (seamInput cellData i) w=if w=closing b ∧ i.val=win b then 1 else 0
    by_cases h : w=closing b ∧ i.val=win b
    · rw [if_pos h,h.1,h.2,right_value]
    · rw [if_neg h]; apply Classical.byContradiction;intro nz
      rcases right_rule b i hi w nz with gt|⟨eq,ii⟩
      · exact le gt
      · exact h ⟨eq.symm,ii⟩
  | succ k ih =>
    let p:=w.take 4
    let mid:=(w.drop 4).take (inside k).length
    let v:=(w.drop 4).drop (inside k).length
    have wh : p++(mid++v)=w := by simp only [p,mid,v,List.take_append_drop]
    have hw' : validWord (4+((inside k).length+2)) w=true := by simpa only [inside,List.length_append] using hw
    obtain ⟨hp,rest⟩:=Strip.valid_split 4 ((inside k).length+2) w hw'
    obtain ⟨hm,hv⟩:=Strip.valid_split (inside k).length 2 _ rest
    have lp:=((Bar.validWord_iff _ _).mp hp).1
    have lm:=((Bar.validWord_iff _ _).mp hm).1
    have lc:=((Bar.validWord_iff _ _).mp (tail_valid_candidate false k)).1
    let outer:=fun j : Fin 27=>Circuits.coordinate (web cellData) (seamInput cellData i) (p++(seamInput cellData j++v))
    let inner:=fun j : Fin 27=>Circuits.coordinate (signedTail k) (seamInput cellData j) mid
    have split : Circuits.coordinate (signedTail (k+1)) (seamInput cellData i) w=total states (fun j=>inner j*outer j) := by
      rw [←wh,signed_recursion R A k _ p mid v (valid_seam i) hp hm hv,physical_seam_sum]
    rw [split]
    have result:=glue_minimum false p (cellTopWord b) mid (candidateTail false k) v cellBottomWord
      (by cases b <;> exact lp) (lm.trans lc.symm) (i.val=win b)
      (by change p++(mid++v)≤candidateTail b (k+1); rw [wh]; exact le) inner outer
      (fun j ja l=>ih false j ja mid hm l) (fun j h=>cell_rule b i j hi p v lp h)
      (fun hh bb ii=>by dsimp only [outer]; rw [hh,bb,ii];exact cell_value b)
    simpa only [wh,candidateTail] using result

theorem signed_leading (R : BarReferences) (A : AtomicCoordinates R) (k : Nat)
    (w : WebMu.Word) (hw : validWord (boundary k).length w=true) (le : w≤candidate k) :
    Circuits.coordinate (signed k) [] w=if w=candidate k then 1 else 0 := by
  let p:=w.take 5
  let mid:=(w.drop 5).take (inside k).length
  let v:=(w.drop 5).drop (inside k).length
  have wh : p++(mid++v)=w := by simp only [p,mid,v,List.take_append_drop]
  have hw' : validWord (5+((inside k).length+3)) w=true := by simpa only [boundary,List.length_append] using hw
  obtain ⟨hp,rest⟩:=Strip.valid_split 5 ((inside k).length+3) w hw'
  obtain ⟨hm,hv⟩:=Strip.valid_split (inside k).length 3 _ rest
  have lp:=((Bar.validWord_iff _ _).mp hp).1
  have lm:=((Bar.validWord_iff _ _).mp hm).1
  have lc:=((Bar.validWord_iff _ _).mp (tail_valid_candidate true k)).1
  let outer:=fun j : Fin 27=>Circuits.coordinate (web leftData) [] (p++(seamInput cellData j++v))
  let inner:=fun j : Fin 27=>Circuits.coordinate (signedTail k) (seamInput cellData j) mid
  have split : Circuits.coordinate (signed k) [] w=total states (fun j=>inner j*outer j) := by
    rw [←wh,closed_recursion R A k p mid v hp hm hv,physical_seam_sum]
  rw [split]
  have result:=glue_minimum true p leftTopWord mid (candidateTail true k) v leftBottomWord lp
    (lm.trans lc.symm) True (by rw [wh];exact le) inner outer
    (fun j ja l=>tail_leading R A _ true j ja mid hm l)
    (fun j nz=>by simpa using left_rule p v j lp nz)
    (fun hh bb _=>by dsimp only [outer]; rw [hh,bb];exact left_value)
  simpa only [wh,candidate,and_true] using result

end MuThree.StripMass.UpperLabel
