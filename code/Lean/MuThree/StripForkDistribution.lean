import MuThree.StripPhysicalCups
import MuThree.StripForkMoments
import MuThree.StripUnitMoment

/-! The scalar moments of the forked physical web at all positive lengths. -/
set_option Elab.async false
namespace MuThree.StripMass.ColoredWords
open MuThree.StripMoments MuThree.StripMass.Circuits MuThree.StripMass.JetLaurent
open WebMu WebMu.Laurent WebMu.Revised WebMu.Revised.Bar WebMu.Revised.Algebra WebMu.Revised.WebCanonical

private theorem upper_signed (R : BarReferences) (A : AtomicCoordinates R) (k : Nat) (w : WebMu.Word)
    (hw : validWord (boundary k).length w=true) : below (Circuits.coordinate (correctedSigned k) [] w) 0 := by
  have cut := boundary_chart k w hw
  generalize e : readOuter k w=out at cut
  obtain ⟨u,us,z⟩:=out
  obtain ⟨hu,len,hs,hz,restore⟩:=cut
  subst k; subst w
  have a:=(signed_closed_word R A _ _ _ hu hs hz false).1
  have b:=(signed_matching_word R A _ _ _ hu hs hz).1
  intro d hd
  have aa:=a d hd
  have bb:=b d hd
  simp only [Circuits.coordinate] at aa bb ⊢
  rw [correctedSigned,realization_eval_add,realization_eval_neg,←Bar.ofList_neg,coefficient_add,aa]
  change 0+coeff (neg _) d=_
  simp only [coeff_neg]; change 0+ -(coefficient (ofList _) d)=_; rw [bb]; decide

def forkWords : Nat → List WebMu.Word
  | 0 => [[]]
  | k+1 => ((forkWords k).map (0::·)) ++ (((forkWords k).map (1::·)) ++ ((forkWords k).map (2::·)))

private theorem words_valid (n : Nat) (w : WebMu.Word) : w∈forkWords n ↔ validWord n w=true := by
  induction n generalizing w with
  | zero => cases w <;> simp [forkWords,Bar.validWord_iff,Ternary]
  | succ n ih =>
    cases w with
    | nil => simp [forkWords,Bar.validWord_iff,Ternary]
    | cons a w =>
      simp only [forkWords,List.mem_append,List.mem_map,List.cons.injEq] 
      have con (v : Nat) : (∃ x∈forkWords n,v=a ∧ x=w) ↔ v=a ∧ w∈forkWords n := by grind
      rw [con 0,con 1,con 2,ih,Bar.validWord_iff,Bar.validWord_iff]
      simp only [Ternary,List.length_cons,Nat.add_right_cancel_iff,List.mem_cons]
      constructor
      · rintro (⟨rfl,he,ht⟩|⟨rfl,he,ht⟩|⟨rfl,he,ht⟩) <;> exact ⟨he,fun v hv=>by rcases hv with rfl|hv; decide; exact ht _ hv⟩
      · rintro ⟨he,ht⟩
        have ha:=ht a (Or.inl rfl)
        have tt:=fun v hv=>ht v (Or.inr hv)
        have hh : a=0 ∨ a=1 ∨ a=2 := by omega
        rcases hh with rfl|rfl|rfl <;> grind

private theorem pref_nd (a : Nat) (xs : List WebMu.Word) (h : xs.Nodup) : (xs.map (a::·)).Nodup :=
  List.Pairwise.map _ (fun _ _ hn he=>hn (List.cons.inj he).2) h

private theorem words_nd (n : Nat) : (forkWords n).Nodup := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [forkWords,List.nodup_append]
    refine ⟨pref_nd 0 _ ih,⟨pref_nd 1 _ ih,pref_nd 2 _ ih,?_⟩,?_⟩
    · simp only [List.mem_map]; grind
    · simp only [List.mem_append,List.mem_map]; grind

private theorem basis_equiv (n : Nat) : (forkWords n).Perm (completeWords n) := by
  apply List.perm_iff_count.mpr;intro w
  have l:=List.nodup_iff_count.mp (words_nd n) w
  have r:=List.nodup_iff_count.mp (completeWords_nodup n) w
  have e:=(words_valid n w).trans (completeWords_mem n w).symm
  by_cases h : w∈forkWords n
  · have := List.count_pos_iff.mpr h; have :=List.count_pos_iff.mpr (e.mp h); omega
  · rw [List.count_eq_zero_of_not_mem h,List.count_eq_zero_of_not_mem (fun hw=>h (e.mpr hw))]

private theorem poly_perm {α : Type} (f : α→Poly) {l m : List α} (p : l.Perm m) : total l f=total m f := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [total_cons,total_cons,ih]
  | swap a b l => simp only [total_cons]; rw [←poly_add_assoc,poly_add_comm (f b) (f a),poly_add_assoc]
  | trans _ _ h g => exact h.trans g

theorem all_word_sum (n : Nat) (f : WebMu.Word→Poly) : wordSum n f=total (completeWords n) f := by
  rw [←poly_perm f (basis_equiv n)]
  induction n generalizing f with
  | zero => simp [wordSum,forkWords]
  | succ n ih => simp only [wordSum,forkWords,Bar.total_append,total_map,ih,Function.comp_def]

private def clip (p : Laurent) (b : Int) := p.filter (fun t=>t.1≤b)

private theorem clip_coeff (p : Laurent) (b d : Int) : coeff (clip p b) d=if d≤b then coeff p d else 0 := by
  induction p with
  | nil => simp [clip,coeff]
  | cons t p ih =>
    obtain ⟨e,a⟩:=t
    change coeff (List.filter _ ((e,a)::p)) d=_
    by_cases he : e≤b <;> by_cases hd : d≤b <;> by_cases ed : e=d <;> simp_all [clip,coeff] <;> omega

theorem jet_product (p q : Poly) (a b : Int) (hp : below p a) (hq : below q b) :
    below (p*q) (a+b) ∧ atHeight (p*q) (a+b)=prod (atHeight p a) (atHeight q b) := by
  induction q using Quotient.inductionOn with
  | _ q =>
    have e : ofList q=ofList (clip q b) := by
      apply poly_ext; intro d
      simp only [coefficient_ofList,clip_coeff]
      split <;> first | rfl | exact hq _ (by omega)
    change below (p*ofList q) (a+b) ∧ atHeight (p*ofList q) (a+b)=prod (atHeight p a) (atHeight (ofList q) b)
    rw [e]
    exact product_bounded p _ a b hp (fun t ht => of_decide_eq_true (List.mem_filter.mp ht).2)

private theorem small_factor (b : Bool) :
    let h:=1+moment b (weightAt 1) (weightAt 1)
    below h 0 ∧ atHeight h 0=(if b then ⟨1,0,1⟩ else ⟨1,1,0⟩) := by
  dsimp only
  cases b with
  | false =>
    have e : 1+moment false (weightAt 1) (weightAt 1)=ofList [(-1,1),(0,1)] :=
      congrArg ofList (by native_decide : Laurent.add Laurent.one (monomial (-1))=[(-1,1),(0,1)])
    rw [e]; exact ⟨upper_of_raw _ _ (by decide),by decide⟩
  | true =>
    have e : 1+moment true (weightAt 1) (weightAt 1)=ofList [(-2,1),(0,1)] :=
      congrArg ofList (by native_decide : Laurent.add Laurent.one (mul (monomial (-1)) (monomial (-1)))=[(-2,1),(0,1)])
    rw [e]; exact ⟨upper_of_raw _ _ (by decide),by decide⟩

private theorem factor_data (s : Signs) (b : Bool) :
    below (forkFactor b s) 0 ∧
    let h:=atHeight (forkFactor b s) 0
    h.constant=1 ∧ (if b then h.linear=0 ∧ h.quadratic=(s.count false:Int) else h.linear=(s.count false:Int)) := by
  induction s with
  | nil =>
    refine ⟨upper_of_raw [(0,1)] 0 (by simp),?_⟩
    cases b <;> decide
  | cons a s ih =>
    cases a with
    | true => simpa only [forkFactor,List.count_cons,beq_false_of_ne (by decide : true≠false),Bool.false_eq_true,if_false] using ih
    | false =>
      have ex:=jet_product _ _ 0 0 (small_factor b).1 ih.1
      refine ⟨ex.1,?_⟩
      have j : atHeight (forkFactor b (false::s)) 0=
          prod (if b then ⟨1,0,1⟩ else ⟨1,1,0⟩) (atHeight (forkFactor b s) 0) :=
        ex.2.trans (congrArg (fun x=>prod x _) (small_factor b).2)
      dsimp only; rw [j]; cases b <;> simp_all [prod]


private theorem negative_ends (k : Nat) : (boundary k).count false=3*(k+2)+3 := by
  have parts : ∀ n, (inside n).count false=3*n+5 := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [inside,List.count_append,List.count_append,ih]
      change 2+((3*n+5)+1)=_; omega
  rw [boundary,List.count_append,List.count_append,parts]
  change 2+((3*k+5)+2)=_; omega

theorem corrected_bounded (R : BarReferences) (A : AtomicCoordinates R) (k : Nat) (w : WebMu.Word)
    (hw : validWord (forkSigns (boundary k)).length w=true) : below (Circuits.coordinate (corrected k) [] w) 0 := by
  let b:=correctedSigned k
  have sup:=(A.circuit_matrix b [] (by decide)).1
  have e:=fork_image R A _ _ sup w hw
  change Circuits.coordinate (corrected k) [] w=_ at e
  intro d hd; rw [e]
  cases eqn : unfork (boundary k) w with
  | none => rfl
  | some a =>
    obtain ⟨u,t⟩:=a
    simp only [weight_coefficient]
    by_cases valid : validWord (boundary k).length u=true
    · exact upper_signed R A k u valid _ (by omega)
    · have zero : ofList ((evalSparse b []).getD u [])=0 := Classical.byContradiction (fun nz=>valid (sup u nz))
      exact congrArg (fun p=>coefficient p (d+t)) zero

private theorem polynomial_moments (n : Nat) (p : WebMu.Word→Poly)
    (bound : ∀ w,validWord n w=true → below (p w) 0) (sq : Bool) :
    let v:=wordSum n (fun w=>moment sq (p w) (p w))
    below v 0 ∧ atHeight v 0=sum (completeWords n) (fun w=>diagonal (atHeight (p w) 0) sq) := by
  dsimp only
  rw [all_word_sum,total_proj]
  constructor
  · apply total_upper;intro w hw
    have h:=bound w ((completeWords_mem n w).mp hw)
    cases sq
    · exact h
    · exact (jet_product _ _ 0 0 h h).1
  · apply sum_eq;intro w hw
    have h:=bound w ((completeWords_mem n w).mp hw)
    cases sq
    · rfl
    · exact (jet_product _ _ 0 0 h h).2

theorem corrected_moments (R : BarReferences) (A : AtomicCoordinates R) (k : Nat) :
    let s:=completeWords (forkSigns (boundary k)).length
    let u:=fun a=>atHeight (Circuits.coordinate (corrected k) [] a) 0
    let m:=sum s u
    let norm:=sum s (fun a=>prod (u a) (u a))
    m.constant=1 ∧ m.linear=169*3^k+9*((k:Int)+2)-2 ∧
    norm.constant=1 ∧ norm.quadratic=169*3^k+9*((k:Int)+2)-2 := by
  let s:=boundary k
  let b:=correctedSigned k
  let signedp:=fun a=>Circuits.coordinate b [] a
  let positivep:=fun a=>Circuits.coordinate (corrected k) [] a
  have bounds:=upper_signed R A k
  have trans (sq : Bool) :
      sum (completeWords (forkSigns s).length) (fun w=>diagonal (atHeight (positivep w) 0) sq)=
      prod (atHeight (forkFactor sq s) 0) (sum (completeWords s.length) (fun w=>diagonal (atHeight (signedp w) 0) sq)) := by
    have h:=polynomial_moments _ signedp bounds sq
    have pos:=polynomial_moments _ positivep (corrected_bounded R A k) sq
    have f:=fork_moments R A sq s (evalSparse b []) (evalSparse b [])
      (A.circuit_matrix b [] (by decide)).1 (A.circuit_matrix b [] (by decide)).1
    have jet:=jet_product _ _ 0 0 (factor_data s sq).1 h.1
    rw [←pos.2,←h.2]
    exact (congrArg (fun p=>atHeight p 0) f).trans jet.2
  have f := trans false
  have q := trans true
  have eq:=signed_correction R A k
  have first:= (factor_data s false).2
  have squared:= (factor_data s true).2
  dsimp only at eq first squared ⊢
  simp only [diagonal,Bool.false_eq_true,if_false,if_true] at f q first squared
  change (sum _ (fun a=>atHeight (positivep a) 0)).constant=_ ∧ (sum _ (fun a=>atHeight (positivep a) 0)).linear=_ ∧
    (sum _ (fun a=>prod (atHeight (positivep a) 0) (atHeight (positivep a) 0))).constant=_ ∧
    (sum _ (fun a=>prod (atHeight (positivep a) 0) (atHeight (positivep a) 0))).quadratic=_
  obtain ⟨v0,v1,t0,t2⟩:=eq
  change (sum _ (fun a=>atHeight (signedp a) 0)).constant=_ at v0
  change (sum _ (fun a=>atHeight (signedp a) 0)).linear=_ at v1
  change (sum _ (fun a=>prod (atHeight (signedp a) 0) (atHeight (signedp a) 0))).constant=_ at t0
  change (sum _ (fun a=>prod (atHeight (signedp a) 0) (atHeight (signedp a) 0))).quadratic=_ at t2
  rw [f,q]
  generalize (sum (completeWords s.length) (fun a=>atHeight (signedp a) 0))=j at v0 v1 ⊢
  generalize (sum (completeWords s.length) (fun a=>prod (atHeight (signedp a) 0) (atHeight (signedp a) 0)))=t at t0 t2 ⊢
  simp only [prod,first.1,first.2,squared.1,squared.2.1,squared.2.2,v0,v1,t0,t2,s,negative_ends,Int.natCast_add,Int.natCast_mul,Int.cast_ofNat_Int]
  omega

private theorem first_proj {α : Type} (xs : List α) (f : α→Jet) :
    (sum xs f).constant=(xs.map (fun x=>(f x).constant)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [StripMoments.sum,plus,List.map_cons,List.sum_cons,ih]

private theorem cast_word_constant {s : Signs} (b : Circuit [] s) (w c : TensorWord s)
    (h : (atHeight (Circuits.coordinate b [] w.val) 0).constant=if w.val=c.val then 1 else 0) :
    coefficient (ofList ((evalSparse b []).getD w.val [])) 0=if w=c then 1 else 0 := by
  have e : (w.val=c.val) ↔ w=c := ⟨Subtype.ext,congrArg Subtype.val⟩
  simpa only [e] using h

theorem corrected_canonical (R : BarReferences) (A : AtomicCoordinates R)
    (W : WebCanonical.References R A.toCoordinateReferences) (k : Nat) :
    ∃ c : TensorWord (forkSigns (boundary k)), circuitCoordinates R A.toCoordinateReferences (corrected k)=
        (W.characterization _).canonical c := by
  let s:=forkSigns (boundary k)
  let basis:=completeWords s.length
  let u:=fun w=>atHeight (Circuits.coordinate (corrected k) [] w) 0
  have mom:=corrected_moments R A k
  dsimp only at mom
  obtain ⟨h0,_,sq0,_⟩:=mom
  change (sum basis u).constant=1 at h0
  change (sum basis (fun w=>prod (u w) (u w))).constant=1 at sq0
  rw [first_proj] at h0 sq0
  obtain ⟨c,mem,all⟩:=unit_of_moments basis (completeWords_nodup _) (fun w=>(u w).constant) h0 sq0
  let cw : TensorWord s:=⟨c,(completeWords_mem _ _).mp mem⟩
  refine ⟨cw,(W.characterization _).unique cw _ (circuitCoordinates_fixed R A.toCoordinateReferences W _) ?_⟩
  constructor
  · intro w d hd
    rw [circuitCoordinates_evaluation]
    exact corrected_bounded R A k _ w.property d hd
  · intro w
    rw [circuitCoordinates_evaluation]
    have exactC:=all w.val ((completeWords_mem _ _).mpr w.property)
    exact cast_word_constant (corrected k) w cw exactC

end MuThree.StripMass.ColoredWords
