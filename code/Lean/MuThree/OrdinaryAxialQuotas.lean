import MuThree.OrdinaryAxialAssignments
namespace MuThree.Ladder.Axial
open Graph

def atTop (f : Edge→Bool) (c : Int) :=
  bit (f (.rung c))+bit (!(f (.topOut (c-1))))+bit (f (.topIn c))
def atBottom (f : Edge→Bool) (c : Int) :=
  bit (!(f (.rung c)))+bit (!(f (.bottomOut (c-1))))+bit (f (.bottomIn c))
def quota (f : Edge→Bool) (c : Int) (m : Bool) :=
  atTop f c=topQuota m ∧ atBottom f c=bottomQuota m
def checks (f : Edge→Bool) (c : Int) : List Bool→Bool→Prop
  | [],r => quota f c r
  | m::ms,r => quota f c m ∧ checks f (c+1) ms r

theorem left_quota (n : Int) (h : 3≤n) (a : Lane→Bool) (m : Bool) :
    quota (expand n a) 1 m ↔ leftOK m (a .leftDirect,a .leftOuter) (markPort a 1) := by
  simp [quota,atTop,atBottom,expand,owner,positive,leftOK,markPort,show (0:Int)≠n-1 by omega,show (1:Int)≠n-1 by omega]

theorem right_quota (n c : Int) (h : 2≤c) (endAt : c=n-1) (a : Lane→Bool) (m : Bool) :
    quota (expand n a) c m ↔ rightOK m (markPort a (c-1)) (a .rightDirect,a .rightOuter) := by
  subst c
  simp [quota,atTop,atBottom,expand,owner,positive,rightOK,markPort,
    show n-1≠0 by omega,show n-1≠1 by omega,show n-1≠n by omega,show n-1-1≠0 by omega]
  omega

theorem middle_quota (n c : Int) (h : 2≤c) (endAt : c<n-1) (a : Lane→Bool) (m : Bool) :
    quota (expand n a) c m ↔ middleOK m (markPort a (c-1)) (a (.across c)) (markPort a c) := by
  simp [quota,atTop,atBottom,expand,owner,positive,middleOK,markPort,show c≠0 by omega,show c≠1 by omega,
    show c≠n by omega,show c-1≠0 by omega,show c-1≠n-1 by omega,show c≠n-1 by omega]
  omega

private theorem checks_pack (n c : Int) (ds : List Bool) (r : Bool) (h : 2≤c)
    (endAt : c+ds.length=n-1) (a : Lane→Bool) :
    checks (expand n a) c ds r ↔ TailLegal r (markPort a (c-1)) ds (packTail a c ds.length) := by
  induction ds generalizing c with
  | nil => exact right_quota n c h (by simpa using endAt) a r
  | cons m ds ih =>
    simp only [checks,List.length_cons,packTail,TailLegal]
    rw [middle_quota n c h (by simp at endAt;omega),ih (c+1) (by omega) (by simp at endAt;omega)]
    simp

def trivalent (f : Edge→Bool) (l : Bool) (ds : List Bool) (r : Bool) := quota f 1 l ∧ checks f 2 ds r

theorem trivalent_packed (l r : Bool) (ds : List Bool) (a : Lane→Bool) :
    trivalent (expand (ds.length+3 : Nat) a) l ds r ↔ Legal l r ds (pack ds a) := by
  simp only [trivalent,Legal,pack]
  rw [left_quota _ (by omega),checks_pack _ _ _ _ (by omega) (by omega)]
  rfl

private theorem quota_agree {n : Nat} {f g : Edge→Bool} (h : ∀e,edgeValid n e→f e=g e)
    {c : Int} (lo : 1≤c) (hi : c<(n:Int)) (m : Bool) : quota f c m ↔ quota g c m := by
  simp [quota,atTop,atBottom,h (.rung c) (by simp [edgeValid];omega),h (.topOut (c-1)) (by simp [edgeValid];omega),
    h (.bottomOut (c-1)) (by simp [edgeValid];omega),h (.topIn c) (by simp [edgeValid];omega),h (.bottomIn c) (by simp [edgeValid];omega)]

theorem trivalent_agree {l r : Bool} {ds : List Bool} {f g : Edge→Bool}
    (h : ∀e,edgeValid (ds.length+3) e → f e=g e) : trivalent f l ds r ↔ trivalent g l ds r := by
  let n := ds.length+3
  have rest (c : Int) (xs : List Bool) (lo : 1≤c) (hi : c+xs.length<(n:Int)) :
      checks f c xs r ↔ checks g c xs r := by
    induction xs generalizing c with
    | nil => exact quota_agree h lo (by simpa using hi) r
    | cons m xs ih =>
      change (_ ∧ checks f (c+1) xs r) ↔ (_ ∧ checks g (c+1) xs r)
      have big : c<(n:Int) := by simp at hi;omega
      rw [quota_agree h lo big m,ih (c+1) (by omega) (by simp at hi;omega)]
  exact and_congr (quota_agree h (c:=1) (by decide) (by omega) l) (rest 2 ds (by decide) (by dsimp [n];omega))

end MuThree.Ladder.Axial
