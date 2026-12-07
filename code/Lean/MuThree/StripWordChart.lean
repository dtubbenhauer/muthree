import MuThree.StripSignedWord
import MuThree.StripColoredMixed

/-! Undo the nesting of the two caps and the interior flowers in their
clockwise boundary order. A physical signed boundary word has one tuple of
local free-wire labels, including words on which the web coefficient vanishes. -/
namespace MuThree.StripMass.Circuits
open WebMu WebMu.Revised WebMu.Revised.Bar

def shell (t m : Nat) (w : WebMu.Word) : WebMu.Word := w.take t ++ (w.drop t).drop m
def coreWord (t m : Nat) (w : WebMu.Word) : WebMu.Word := (w.drop t).take m

private theorem cutWords (t m b : Nat) (w : WebMu.Word) (h : validWord (t+(m+b)) w=true) :
    validWord (t+b) (shell t m w)=true ∧ validWord m (coreWord t m w)=true ∧
    (shell t m w).take t ++ (coreWord t m w ++ (shell t m w).drop t)=w := by
  have h₁ := Strip.valid_split t (m+b) w h
  have h₂ := Strip.valid_split m b _ h₁.2
  have lt := ((Bar.validWord_iff _ _).mp h₁.1).1
  refine ⟨validWord_append_local h₁.1 h₂.2,h₂.1,?_⟩
  simp only [shell,coreWord,List.take_left' lt,List.drop_left' lt,List.take_append_drop]

private theorem unnest (t m b : Nat) (w v : WebMu.Word) (hw : validWord (t+b) w=true)
    (hv : validWord m v=true) :
    let z:=w.take t ++ (v ++ w.drop t)
    shell t m z=w ∧ coreWord t m z=v := by
  have lt := ((Bar.validWord_iff _ _).mp (Strip.valid_split t b w hw).1).1
  have lm := ((Bar.validWord_iff _ _).mp hv).1
  simp only [shell,coreWord,List.take_left' lt,List.drop_left' lt,List.take_left' lm,List.drop_left' lm,
    List.take_append_drop,and_self]

def readTail : Nat → WebMu.Word → (List Nat × Nat)
  | 0,w => ([],freeCode rightData w)
  | k+1,w =>
    let len := (inside k).length
    let rest := readTail k (coreWord 4 len w)
    (freeCode cellData (shell 4 len w)::rest.1,rest.2)

def readOuter (k : Nat) (w : WebMu.Word) : Nat × List Nat × Nat :=
  (freeCode leftData (shell 5 (inside k).length w),readTail k (coreWord 5 (inside k).length w))

theorem tail_restore (us : List Nat) (z : Nat) (bounds : ∀u∈us,u<729) (last : z<59049) :
    readTail us.length (tailWord us z)=(us,z) := by
  induction us with
  | nil => exact congrArg (fun a => ([],a)) (exterior_inverse .right z last).1
  | cons u us ih =>
    have hu := exterior_inverse .cell u (bounds u (by simp))
    dsimp only [diagram] at hu
    have ht (v : Nat) (hv : v∈us) := bounds v (by simp [hv])
    have back := unnest 4 (inside us.length).length 2 _ _ hu.2 (tail_valid us z ht last)
    simp only [List.length_cons,tailWord,readTail,back.1,back.2,hu.1,ih ht]

theorem tail_rebuild (k : Nat) (w : WebMu.Word) (hw : validWord (inside k).length w=true) :
    let (us,z):=readTail k w
    us.length=k ∧ (∀u∈us,u<729) ∧ z<59049 ∧ tailWord us z=w := by
  induction k generalizing w with
  | zero =>
    have data:=exterior_onto .right w hw
    exact ⟨rfl,by simp,data.1,data.2⟩
  | succ k ih =>
    have h : validWord (4+((inside k).length+2)) w=true := by
      simpa only [inside,List.length_append] using hw
    have a := cutWords 4 (inside k).length 2 w h
    have label := exterior_onto .cell _ a.1
    -- The components of readTail are used in both the constructor and induction hypothesis.
    simp only [readTail]
    have sub := ih _ a.2.1
    generalize eqn : readTail k (coreWord 4 (inside k).length w)=out at sub ⊢
    dsimp only [diagram] at label
    obtain ⟨xs,y⟩:=out
    obtain ⟨len,all,final,reconstruct⟩:=sub
    refine ⟨by simp [len],?_,final,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|inTail
      · exact label.1
      · exact all _ inTail
    · rw [tailWord,label.2,reconstruct]
      exact a.2.2

theorem boundary_chart (k : Nat) (w : WebMu.Word) (hw : validWord (boundary k).length w=true) :
    let (u,us,z):=readOuter k w
    u<6561 ∧ us.length=k ∧ (∀v∈us,v<729) ∧ z<59049 ∧ outerWord u us z=w := by
  have h : validWord (5+((inside k).length+3)) w=true := by
    simpa only [boundary,List.length_append] using hw
  have parts := cutWords 5 (inside k).length 3 w h
  have label := exterior_onto .left _ parts.1
  dsimp only [diagram] at label
  have sub := tail_rebuild k _ parts.2.1
  simp only [readOuter]
  generalize e : readTail k (coreWord 5 (inside k).length w)=out at sub ⊢
  obtain ⟨xs,z⟩ := out
  obtain ⟨len,all,last,restore⟩ := sub
  refine ⟨label.1,len,all,last,?_⟩
  rw [outerWord,label.2,restore]
  exact parts.2.2

theorem boundary_restore (u : Nat) (us : List Nat) (z : Nat) (hu : u<6561)
    (bounds : ∀v∈us,v<729) (hz : z<59049) :
    readOuter us.length (outerWord u us z)=(u,us,z) := by
  have a := exterior_inverse .left u hu
  dsimp only [diagram] at a
  have split := unnest 5 (inside us.length).length 3 _ _ a.2 (tail_valid _ _ bounds hz)
  simp only [readOuter,outerWord,split.1,split.2,a.1,tail_restore _ _ bounds hz]

end MuThree.StripMass.Circuits

/-! The same chart evaluates the six-arc reductions of all the sewn flowers. -/
set_option Elab.async false
namespace MuThree.StripMass.Circuits
open WebMu WebMu.Revised WebMu.Revised.Algebra WebMu.Revised.Bar
open MuThree.StripMass.ColoredWords MuThree.StripMass.LocalMoments MuThree.StripMass.JetLaurent
open MuThree.StripMoments

private theorem splice_empty (R : BarReferences) (A : AtomicCoordinates R)
    {top bot target : Signs} (outer : Circuit [] (top++([]++bot))) (inner : Circuit [] target)
    (pre mid post : WebMu.Word) (hp : validWord top.length pre=true)
    (hm : validWord target.length mid=true) (hs : validWord bot.length post=true) :
    coordinate (insert (top:=top) (seam:=[]) (bottom:=bot) outer inner) [] (pre++(mid++post))=
    coordinate inner [] mid * coordinate outer [] (pre++post) := by
  rw [splice_coordinate R A outer inner [] pre mid post (by decide) hp hm hs]
  simp only [List.length_nil,show completeWords 0=[[]] by rfl,total_cons,total_nil,poly_add_zero,List.nil_append]

private theorem symmetric (a b : Jet) : prod a b=prod b a := by
  cases a; cases b; simp only [prod,Jet.mk.injEq]; grind

private theorem cupJet (f : Frag) (z : Nat) (valid : z<3^(diagram f).free.length) :
    let q:=(evalSparse (matching (diagram f)) []).getD (freeWord (diagram f) z) []
    (∀t∈q,t.1≤0) ∧ atHeight (ofList q) 0=read ((matchingCoordinates f).getD z ∅) 0 0 :=
  clockwise_cup_jet f z valid

theorem signed_matching_tail (R : BarReferences) (A : AtomicCoordinates R) (us : List Nat) (z : Nat)
    (bounds : ∀u∈us,u<729) (last : z<59049) :
    let p:=Circuits.coordinate (matchingTail us.length) [] (tailWord us z)
    below p 0 ∧ atHeight p 0=cupWord (fragments us.length) (us++[z]) := by
  induction us with
  | nil =>
    dsimp only
    have data := cupJet .right z last
    refine ⟨upper_of_raw _ _ data.1,?_⟩
    change atHeight _ 0=prod _ one
    exact data.2.trans (by
      generalize LocalMoments.read ((matchingCoordinates .right).getD z ∅) 0 0 = v
      cases v; simp [prod,one])
  | cons u us ih =>
    have hu := exterior_inverse .cell u (bounds _ (by simp))
    dsimp only [diagram] at hu
    have halves := Strip.valid_split 4 2 _ hu.2
    have tailok (v : Nat) (hv : v∈us) := bounds v (by simp [hv])
    have data := cupJet .cell u (bounds _ (by simp))
    have fact := ih tailok
    let q:=(evalSparse (matching cellData) []).getD (freeWord cellData u) []
    have eqn : Circuits.coordinate (matchingTail (u::us).length) [] (tailWord (u::us) z)=
      Circuits.coordinate (matchingTail us.length) [] (tailWord us z) * ofList q := by
      rw [tailWord,List.length_cons,matchingTail,splice_empty R A (top:=midTop) (bot:=midBottom) (target:=inside us.length) (matching cellData) (matchingTail us.length) _ _ _ halves.1 (tail_valid us z tailok last) halves.2,List.take_append_drop]
      rfl
    have body := product_bounded _ q 0 0 fact.1 data.1
    dsimp only; rw [eqn]; refine ⟨body.1,?_⟩
    change atHeight _ (0+0)=prod _ _
    rw [body.2,fact.2,symmetric]
    exact congrArg (fun t => prod t _) data.2

theorem signed_matching_word (R : BarReferences) (A : AtomicCoordinates R)
    (u : Nat) (us : List Nat) (z : Nat) (hu : u<6561) (bounds : ∀v∈us,v<729) (hz : z<59049) :
    let p:=Circuits.coordinate (matchSigned us.length) [] (outerWord u us z)
    below p 0 ∧ atHeight p 0=cupWord (.left::fragments us.length) (u::us++[z]) := by
  have input := (exterior_inverse .left u hu).2
  dsimp only [diagram] at input
  have halves := Strip.valid_split 5 3 _ input
  have data := cupJet .left u hu
  have fact := signed_matching_tail R A us z bounds hz
  let q:=(evalSparse (matching leftData) []).getD (freeWord leftData u) []
  have eqn : Circuits.coordinate (matchSigned us.length) [] (outerWord u us z)=
      Circuits.coordinate (matchingTail us.length) [] (tailWord us z)*ofList q := by
    rw [outerWord,matchSigned,splice_empty R A (top:=leftTop) (bot:=leftBottom) (target:=inside us.length) (matching leftData) (matchingTail us.length) _ _ _ halves.1 (tail_valid us z bounds hz) halves.2,List.take_append_drop]
    rfl
  have body := product_bounded _ q 0 0 fact.1 data.1
  dsimp only; rw [eqn]; refine ⟨body.1,?_⟩
  change atHeight _ (0+0)=prod _ _
  rw [body.2,fact.2,symmetric]
  exact congrArg (fun t => prod t _) data.2

end MuThree.StripMass.Circuits
