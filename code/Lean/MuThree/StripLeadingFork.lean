import MuThree.StripLeadingSupport

/-! Exact transport of the least signed word through ordinary exterior
forks. An ascending pair is the smallest preimage of each signed letter. -/
set_option Elab.async false
namespace MuThree.StripMass.UpperLabel
open WebMu WebMu.Laurent WebMu.Revised WebMu.Revised.Algebra WebMu.Revised.Bar
open MuThree.StripMass.Circuits
def orderedPair (a : Nat) : WebMu.Word :=
  if a=0 then [0,1] else if a=1 then [0,2] else [1,2]
private theorem pair_len (a : Nat) : (orderedPair a).length=2 := by
  unfold orderedPair;split <;> first | rfl | split <;> rfl

def liftWord : Signs → WebMu.Word → WebMu.Word
  | [],_ => []
  | _,[] => []
  | true::s,a::u => a::liftWord s u
  | false::s,a::u => orderedPair a++liftWord s u

private theorem trio {a : Nat} (h : a<3) : a=0 ∨ a=1 ∨ a=2 := by omega
private theorem front {a n : Nat} {u : WebMu.Word} (h : validWord (n+1) (a::u)=true) :
    a<3 ∧ validWord n u=true := by
  obtain ⟨len,tern⟩:=(Bar.validWord_iff _ _).mp h
  exact ⟨tern a (by simp),(Bar.validWord_iff _ _).mpr
    ⟨by simpa using len,fun x hx=>tern x (by simp [hx])⟩⟩
private theorem add_front {a n : Nat} {u : WebMu.Word} (h : a<3) (v : validWord n u=true) :
    validWord (n+1) (a::u)=true := by
  obtain ⟨len,tern⟩:=(Bar.validWord_iff _ _).mp v
  apply (Bar.validWord_iff _ _).mpr
  exact ⟨by simp [len],fun x hx=>by rcases List.mem_cons.mp hx with rfl|hx;exact h;exact tern _ hx⟩

theorem lift_valid (s : Signs) (u : WebMu.Word) (h : validWord s.length u=true) :
    validWord (forkSigns s).length (liftWord s u)=true ∧ unfork s (liftWord s u)=some (u,0) := by
  induction s generalizing u with
  | nil =>
    have len:=((Bar.validWord_iff _ _).mp h).1
    have nil:=List.length_eq_zero_iff.mp len
    subst u; decide
  | cons sign s ih =>
    cases u with
    | nil => have :=((Bar.validWord_iff _ _).mp h).1; simp at this
    | cons a u =>
      obtain ⟨ha,hv⟩:=front h
      obtain ⟨v,inv⟩:=ih u hv
      cases sign with
      | true =>
        exact ⟨add_front ha v,by simp only [liftWord,unfork,inv,Option.map_some]⟩
      | false =>
        rcases trio ha with rfl|rfl|rfl <;> constructor <;>
          first | exact add_front (by decide) (add_front (by decide) v) | simp [orderedPair,liftWord,unfork,inv]

private theorem common_prefix (p a b : WebMu.Word) (h : a<b) : p++a<p++b := by
  induction p with
  | nil => exact h
  | cons t p ih => exact List.Lex.cons ih

theorem lift_strict (s : Signs) (u v : WebMu.Word) (hu : validWord s.length u=true) (hv : validWord s.length v=true)
    (lt : u<v) : liftWord s u < liftWord s v := by
  induction s generalizing u v with
  | nil =>
    have l:=((Bar.validWord_iff _ _).mp hv).1
    rw [List.length_eq_zero_iff.mp l] at lt; exact False.elim (List.not_lt_nil _ lt)
  | cons sign s ih =>
    cases u with
    | nil => have :=((Bar.validWord_iff _ _).mp hu).1; simp at this
    | cons a u =>
      cases v with
      | nil => exact False.elim (List.not_lt_nil _ lt)
      | cons b v =>
        obtain ⟨ha,hU⟩:=front hu
        obtain ⟨hb,hV⟩:=front hv
        rcases List.cons_lt_cons_iff.mp lt with ab|⟨rfl,uv⟩
        · cases sign with
          | true => exact List.Lex.rel ab
          | false =>
            have ord : orderedPair a<orderedPair b := by
              rcases trio ha with rfl|rfl|rfl <;> rcases trio hb with rfl|rfl|rfl <;> first | decide | omega
            have len : (orderedPair a).length=(orderedPair b).length := (pair_len a).trans (pair_len b).symm
            exact prefix_strict len ord _ _
        · cases sign
          · exact common_prefix _ _ _ (ih _ _ hU hV uv)
          · exact List.Lex.cons (ih _ _ hU hV uv)

theorem unfold_lift_lower (s : Signs) (w u : WebMu.Word) (d : Nat)
    (hw : validWord (forkSigns s).length w=true) (hf : unfork s w=some (u,d)) :
    validWord s.length u=true ∧ (liftWord s u=w ∨ liftWord s u<w) := by
  induction s generalizing w u d with
  | nil =>
    have l:=((Bar.validWord_iff _ _).mp hw).1
    rw [List.length_eq_zero_iff.mp l] at hf ⊢
    simp [unfork] at hf; obtain ⟨rfl,rfl⟩:=hf; exact ⟨by decide,Or.inl rfl⟩
  | cons sign s ih =>
    cases w with
    | nil => cases sign <;> simp [unfork] at hf
    | cons a w =>
      cases sign with
      | true =>
        obtain ⟨ha,h⟩:=front hw
        cases e : unfork s w with
        | none => simp [unfork,e] at hf
        | some z =>
          obtain ⟨t,k⟩:=z
          simp only [unfork,e,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hf
          obtain ⟨rfl,rfl⟩:=hf
          obtain ⟨ok,eq|lt⟩:=ih w t k h e
          · exact ⟨add_front ha ok,Or.inl (congrArg (a::·) eq)⟩
          · exact ⟨add_front ha ok,Or.inr (List.Lex.cons lt)⟩
      | false =>
        cases w with
        | nil => simp [unfork] at hf
        | cons b w =>
          obtain ⟨ha,v⟩:=front hw
          obtain ⟨hb,h⟩:=front v
          by_cases ab : a=b
          · simp [unfork,ab] at hf
          cases e : unfork s w with
          | none => simp [unfork,ab,e] at hf
          | some z =>
            obtain ⟨t,k⟩:=z
            simp only [unfork,if_neg ab,e,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hf
            obtain ⟨rfl,rfl⟩:=hf
            obtain ⟨ok,small⟩:=ih _ _ _ h e
            have dig : a+b-1<3 := by rcases trio ha with rfl|rfl|rfl <;> omega
            refine ⟨add_front dig ok,?_⟩
            have pairs : orderedPair (a+b-1)=[a,b] ∨ orderedPair (a+b-1)<[a,b] := by
              rcases trio ha with rfl|rfl|rfl <;> rcases trio hb with rfl|rfl|rfl <;> first | decide | omega
            change orderedPair (a+b-1)++liftWord s t=[a,b]++w ∨ orderedPair (a+b-1)++liftWord s t<[a,b]++w
            rcases pairs with same|less
            · rw [same];rcases small with he|ht
              · exact Or.inl (congrArg ([a,b]++·) he)
              · exact Or.inr (common_prefix _ _ _ ht)
            · have l : (orderedPair (a+b-1)).length=[a,b].length := pair_len _
              exact Or.inr (prefix_strict l less _ _)

def posWord (k : Nat) := liftWord (boundary k) (candidate k)
def posIndex (k : Nat) : WebCanonical.TensorWord (forkSigns (boundary k)) :=
  ⟨posWord k,(lift_valid _ _ (candidate_valid k)).1⟩
def positiveWeb (k : Nat) := Circuit.compose (signed k) (fork (boundary k))

private theorem word_order (x y : WebMu.Word) : x<y ∨ x=y ∨ y<x := by
  induction x generalizing y with
  | nil => cases y with
           | nil => exact Or.inr (Or.inl rfl)
           | cons a y => exact Or.inl List.Lex.nil
  | cons a x ih =>
    cases y with
    | nil => exact Or.inr (Or.inr List.Lex.nil)
    | cons b y =>
      rcases Nat.lt_trichotomy a b with l|rfl|l
      · exact Or.inl (List.Lex.rel l)
      · rcases ih y with h|rfl|h
        · exact Or.inl (List.Lex.cons h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (List.Lex.cons h))
      · exact Or.inr (Or.inr (List.Lex.rel l))

theorem fork_web_leading (R : BarReferences) (A : AtomicCoordinates R) (k : Nat) :
    Circuits.coordinate (positiveWeb k) [] (posWord k)=1 ∧
    ∀ w : WebMu.Word,w<posWord k → Circuits.coordinate (positiveWeb k) [] w=0 := by
  let s:=boundary k
  let c:=candidate k
  let tab:=evalSparse (signed k) []
  have hs:=(A.circuit_matrix (signed k) [] (by decide)).1
  have hc:validWord s.length c=true := candidate_valid k
  have forked:=lift_valid s c hc
  constructor
  · have f:=fork_image R A s tab hs _ forked.1
    rw [forked.2] at f
    change _=1*Circuits.coordinate (signed k) [] c at f
    rw [poly_one_mul,signed_leading R A k c hc (word_irrefl c),if_pos rfl] at f
    exact f
  · intro w lt
    by_cases hv : validWord (forkSigns s).length w=true
    · have f:=fork_image R A s tab hs w hv
      change Circuits.coordinate (positiveWeb k) [] w=_ at f
      rw [f]
      cases e : unfork s w with
      | none => rfl
      | some p =>
        obtain ⟨u,d⟩:=p
        obtain ⟨valid,order⟩:=unfold_lift_lower s w u d hv e
        have ul : u<c := by
          rcases word_order u c with ok|same|rev
          · exact ok
          · subst u
            rcases order with he|later
            · exact False.elim (word_irrefl w (by simpa only [posWord,←he] using lt))
            · exact False.elim (List.lex_asymm Nat.lt_asymm later lt)
          · have monotone:=lift_strict s c u hc valid rev
            rcases order with he|later
            · rw [he] at monotone;exact False.elim (List.lex_asymm Nat.lt_asymm monotone lt)
            · have cumulative : liftWord s c<w := List.lex_trans Nat.lt_trans monotone later
              exact False.elim (List.lex_asymm Nat.lt_asymm cumulative lt)
        have le : u≤c := List.lex_asymm Nat.lt_asymm ul
        have zz:= signed_leading R A k u valid le
        have ne : u≠c := by rintro rfl;exact word_irrefl _ ul
        rw [if_neg ne] at zz
        change weightAt d*Circuits.coordinate (signed k) [] u=0
        rw [zz,poly_mul_zero]
    · have sup:=(A.circuit_matrix (positiveWeb k) [] (by decide)).1
      exact Classical.byContradiction (fun nz=>hv (sup w nz))

private theorem no_matching_prefix :
    (evalSparse (matching leftData) []).toList.all
      (fun e=>decide (e.1.take 5≠leftTopWord))=true := by native_decide

theorem matching_at_candidate (R : BarReferences) (A : AtomicCoordinates R) (k : Nat) :
    Circuits.coordinate (matchSigned k) [] (candidate k)=0 := by
  have h:=splice_coordinate R A (top:=leftTop) (seam:=[]) (bot:=leftBottom)
    (matching leftData) (matchingTail k) [] leftTopWord (candidateTail true k) leftBottomWord
    (by decide) (by decide) (tail_valid_candidate true k) (by decide)
  change Circuits.coordinate (matchSigned k) [] (candidate k)=_ at h
  rw [h]
  change total [[]] _=0
  rw [total_cons,total_nil,poly_add_zero]
  have z : (evalSparse (matching leftData) []).getD (leftTopWord++leftBottomWord) []=[] := by
    apply Classical.byContradiction;intro ne
    have rr := map_valid_nonzero _ (fun w : WebMu.Word=>decide (w.take 5≠leftTopWord)) no_matching_prefix _ ne
    exact (of_decide_eq_true rr) rfl
  change _*ofList ((evalSparse (matching leftData) []).getD (leftTopWord++leftBottomWord) [])=0
  rw [z,ofList_empty,poly_mul_zero]

theorem corrected_at_candidate (R : BarReferences) (A : AtomicCoordinates R) (k : Nat) :
    Circuits.coordinate (corrected k) [] (posWord k)=1 := by
  have l:=lift_valid _ _ (candidate_valid k)
  have h:=fork_image R A _ _ (A.circuit_matrix (ColoredWords.correctedSigned k) [] (by decide)).1 _ l.1
  rw [l.2] at h
  change _=1*Circuits.coordinate (ColoredWords.correctedSigned k) [] (candidate k) at h
  rw [poly_one_mul] at h
  have a:=signed_leading R A k _ (candidate_valid k) (word_irrefl _)
  rw [if_pos rfl] at a
  have m:=matching_at_candidate R A k
  change Circuits.coordinate (corrected k) [] (posWord k)=_ at h
  rw [h]
  simp only [Circuits.coordinate,ColoredWords.correctedSigned,realization_eval_add,realization_eval_neg]
  change Circuits.coordinate (signed k) [] (candidate k) + Circuits.coordinate (matchSigned k) [] (candidate k)*_=_
  rw [a,m,poly_zero_mul,poly_add_zero]

theorem canonical_at_paper_word (R : BarReferences) (A : AtomicCoordinates R)
    (W : WebCanonical.References R A.toCoordinateReferences) (k : Nat) :
    WebCanonical.circuitCoordinates R A.toCoordinateReferences (corrected k)=(W.characterization _).canonical (posIndex k) := by
  obtain ⟨c,he⟩:=ColoredWords.corrected_canonical R A W k
  have diag := (W.characterization _).leading c |>.2 (posIndex k)
  rw [←he,WebCanonical.circuitCoordinates_evaluation] at diag
  change coefficient (Circuits.coordinate (corrected k) [] (posWord k)) 0 = if posIndex k=c then 1 else 0 at diag
  rw [corrected_at_candidate R A k] at diag
  by_cases e : posIndex k=c
  · rw [e];exact he
  · rw [if_neg e] at diag;exact False.elim ((by decide : coefficient (1:Poly) 0≠0) diag)

end MuThree.StripMass.UpperLabel
