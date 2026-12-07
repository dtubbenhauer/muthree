import MuThree.StripLeadingFork

/-! The explicit forked upper label is a balanced dominant word. The
chamber walk can be evaluated before and after every repeated flower. -/
set_option Elab.async false
namespace MuThree.StripMass.UpperLabel
open WebMu WebMu.Revised WebMu.Revised.Bar WebMu.Revised.Family WebMu.Revised.Family.Letter
open MuThree.StripMass.Circuits

def upperFamily (k : Nat) : Family.Word := (posWord k).map decodeLetter
def half (k : Nat) := 3*(k+2)+3
def upperPerm (k : Nat) := permutation (upperFamily k)

private theorem lift_cat (s t : Signs) (u v : WebMu.Word) (h : u.length=s.length) :
    liftWord (s++t) (u++v)=liftWord s u++liftWord t v := by
  induction s generalizing u with
  | nil => have e:=List.length_eq_zero_iff.mp h;subst u;rfl
  | cons b s ih =>
    cases u with
    | nil => simp at h
    | cons a u =>
      have ht : u.length=s.length := by simpa using h
      cases b <;> simp [liftWord,ih _ ht,List.append_assoc]

def topBlock (first : Bool) : Family.Word := if first then [B,A,C,A,B,B] else [A,A,C,A,B,B]
def startBlock : Family.Word := [A,A,A,B,A,B,B]
def closeBlock (first : Bool) : Family.Word := topBlock first++[A,A,C,A,C,C,C,B,C]
def downBlock : Family.Word := [C,B,C]
def lastBlock : Family.Word := [C,B,C,B,C]
def pathTail (b : Bool) : Nat→Family.Word
  | 0 => closeBlock b
  | k+1 => topBlock b ++ (pathTail false k ++ downBlock)
private theorem tail_letters (b : Bool) (k : Nat) :
    (liftWord (inside k) (candidateTail b k)).map decodeLetter=pathTail b k := by
  induction k generalizing b with
  | zero => cases b <;> rfl
  | succ k ih =>
    simp only [inside,candidateTail,pathTail]
    have L : (cellTopWord b).length=midTop.length := by cases b <;> rfl
    rw [lift_cat _ _ _ _ L,lift_cat _ _ _ _ ((Bar.validWord_iff _ _).mp (tail_valid_candidate false k)).1]
    simp only [List.map_append,ih]
    cases b <;> rfl

theorem physical_family (k : Nat) : upperFamily k=startBlock++(pathTail true k++lastBlock) := by
  unfold upperFamily posWord candidate boundary
  rw [lift_cat _ _ _ _ (by decide : leftTopWord.length=leftTop.length),
    lift_cat _ _ _ _ ((Bar.validWord_iff _ _).mp (tail_valid_candidate true k)).1]
  simp only [List.map_append,tail_letters]
  rfl

private theorem middle_chamber (k : Nat) (x y : Int) (hx : 0≤x) (hy : 3≤y) :
    Safe (x,y) (pathTail false k) ∧ Family.run (x,y) (pathTail false k)=(x+3,y-3) := by
  induction k generalizing x y with
  | zero =>
    simp only [pathTail,closeBlock,topBlock,Bool.false_eq_true,if_false,List.cons_append,List.nil_append,Safe,Family.step,Family.run,Prod.mk.injEq]
    omega
  | succ k ih =>
    have cut : Family.run (x,y) (topBlock false)=(x+1,y+1) := by
      simp only [topBlock,Bool.false_eq_true,if_false,Family.run,Family.step,Prod.mk.injEq];omega
    obtain ⟨hs,hr⟩:=ih (x+1) (y+1) (by omega) (by omega)
    simp only [pathTail,safe_append,run_append,cut,hr]
    refine ⟨⟨?_,hs,?_⟩,?_⟩ <;> simp only [topBlock,Bool.false_eq_true,if_false,downBlock,Safe,Family.step,Family.run,Prod.mk.injEq] <;> omega

private theorem first_chamber (k : Nat) : Safe (1,3) (pathTail true k) ∧ Family.run (1,3) (pathTail true k)=(2,1) := by
  cases k with
  | zero => decide
  | succ k =>
    have hs:=middle_chamber k 0 5 (by decide) (by decide)
    simp only [pathTail,safe_append,run_append]
    change (Safe (1,3) (topBlock true) ∧ Safe (0,5) (pathTail false k) ∧ Safe (Family.run (0,5) (pathTail false k)) downBlock) ∧
      Family.run (Family.run (0,5) (pathTail false k)) downBlock=(2,1)
    rw [hs.2]
    exact ⟨⟨by decide,hs.1,by decide⟩,by decide⟩

theorem upper_dominant (k : Nat) : Dominant (upperFamily k) ∧ Family.run (0,0) (upperFamily k)=(0,0) := by
  have h:=first_chamber k
  rw [physical_family]
  simp only [Dominant,safe_append,run_append]
  change (Safe (0,0) startBlock ∧ Safe (1,3) (pathTail true k) ∧ Safe (Family.run (1,3) (pathTail true k)) lastBlock) ∧
    Family.run (Family.run (1,3) (pathTail true k)) lastBlock=(0,0)
  rw [h.2]
  exact ⟨⟨by decide,h.1,by decide⟩,by decide⟩

private theorem run_counts (w : Family.Word) (x y : Int) : Family.run (x,y) w=
    (x+(count A w:Int)-(count B w:Int),y+(count B w:Int)-(count C w:Int)) := by
  induction w generalizing x y with
  | nil => simp [Family.run,count]
  | cons a w ih => cases a <;> simp [count,Family.run,Family.step,ih,Prod.mk.injEq] <;> omega

theorem upper_balanced (k : Nat) : Balanced (upperFamily k) (half k) := by
  have endAt:=(upper_dominant k).2
  rw [run_counts,Prod.mk.injEq] at endAt
  have v := ((Bar.validWord_iff _ _).mp (posIndex k).property).1
  have l := congrArg List.length (all_top_size k)
  simp only [positive,List.length_replicate] at l
  have size : (upperFamily k).length=3*half k := by simp only [upperFamily,List.length_map];exact v.trans l
  have all:=total_counts (upperFamily k)
  intro t;cases t <;> omega

theorem upper_encoding (k : Nat) : (posIndex k).val=encodeLetters (upperFamily k) :=
  (Strip.Variation.recode (posWord k) ((Bar.validWord_iff _ _).mp (posIndex k).property).2).symm

end MuThree.StripMass.UpperLabel
