import MuThree.StripFullWords

/-! The unreduced and reduced web moments on the same complete signed
clockwise tensor basis. The matching has one constant coordinate. -/
set_option Elab.async false
namespace MuThree.StripMass.ColoredWords
open MuThree.StripMoments MuThree.StripMass.Circuits MuThree.StripMass.LocalMoments MuThree.StripMass.Rows
open WebMu WebMu.Revised WebMu.Revised.Bar

def atomCup (f : Frag) (z : Nat) := LocalMoments.read ((matchingCoordinates f).getD z ∅) 0 0
def diagonal (w : Jet) (square : Bool) := if square then prod w w else w

private theorem rearrange (a b c d : Jet) : prod (prod a b) (prod c d)=prod (prod a c) (prod b d) := by
  cases a; cases b; cases c; cases d; simp only [prod,Jet.mk.injEq]; constructor <;> grind
private theorem diag_mul (a b : Jet) (sq : Bool) : diagonal (prod a b) sq=prod (diagonal a sq) (diagonal b sq) := by
  cases sq <;> simp [diagonal,rearrange]

private theorem plus_sum {α} (xs ys : List α) (f : α→Jet) : sum (xs++ys) f=plus (sum xs f) (sum ys f) := by
  induction xs with
  | nil => simp [sum,plus,zero]
  | cons a xs ih => rw [List.cons_append,sum,ih,sum]; simp [plus,Jet.mk.injEq]; omega
private theorem productSum {α β} (xs : List α) (g : α→List β) (f : β→Jet) :
    sum (xs.flatMap g) f=sum xs (fun a=>sum (g a) f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.flatMap_cons,plus_sum,ih,sum]

def cupLayer (f : Frag) (square : Bool) := sum (fullCodes f) (fun z=>diagonal (atomCup f z) square)

private def finiteData (f : Frag) : Bool :=
  let h:=matchingCoordinates f
  let a:=fastSum (fullCodes f) (fun z=>LocalMoments.read (h.getD z ∅) 0 0)
  let b:=fastSum (fullCodes f) (fun z=>let t:=LocalMoments.read (h.getD z ∅) 0 0; prod t t)
  let count:=(cups f).length
  a.constant==1 && a.linear==(count:Int) && b.constant==1 && b.linear==0 && b.quadratic==(count:Int)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem localCheck (f : Frag) : finiteData f=true := by cases f <;> native_decide

private theorem cup_layer (f : Frag) :
    (cupLayer f false).constant=1 ∧ (cupLayer f false).linear=((cups f).length:Int) ∧
    cupLayer f true=⟨1,0,((cups f).length:Int)⟩ := by
  have h := localCheck f
  simp only [finiteData,Bool.and_eq_true,beq_iff_eq,fast_sum_correct] at h
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩:=h
  refine ⟨a,b,?_⟩
  have hc : (cupLayer f true).constant=1 := c
  have hd : (cupLayer f true).linear=0 := d
  have he : (cupLayer f true).quadratic=(cups f).length := e
  cases eqn : cupLayer f true with | mk x y z =>
    rw [eqn] at hc hd he
    exact (Jet.mk.injEq ..).mpr ⟨hc,hd,he⟩

private theorem cup_rec (f : Frag) (fs : List Frag) (sq : Bool) :
    sum (labels (f::fs)) (fun w=>diagonal (cupWord (f::fs) w) sq)=
      prod (cupLayer f sq) (sum (labels fs) (fun w=>diagonal (cupWord fs w) sq)) := by
  rw [labels,productSum,cupLayer,sum_left]
  apply sum_eq; intro z _
  rw [sum_map,sum_right]
  apply sum_eq;intro t _
  exact diag_mul (atomCup f z) _ sq

private def cupCount (fs : List Frag) := (fs.map (fun f=>(cups f).length)).sum

theorem cup_raw (fs : List Frag) :
    let first:=sum (labels fs) (fun w=>diagonal (cupWord fs w) false)
    let norm:=sum (labels fs) (fun w=>diagonal (cupWord fs w) true)
    first.constant=1 ∧ first.linear=(cupCount fs:Int) ∧ norm=⟨1,0,(cupCount fs:Int)⟩ := by
  induction fs with
  | nil => decide
  | cons f fs ih =>
    dsimp only at *
    rw [cup_rec,cup_rec,(ih.2.2),(cup_layer f).2.2]
    have part:=cup_layer f
    simp [prod,part.1,part.2.1,ih.1,ih.2.1,cupCount,List.sum_cons,Int.add_comm]

private theorem flower_cups (k : Nat) : cupCount (family k)=3*(k+2)+3 := by
  have sums : ∀ n, cupCount (fragments n)=3*n+5 := by
    intro n
    induction n with
    | zero => decide
    | succ n ih => change 3+cupCount (fragments n)=_; omega
  change 4+cupCount (fragments k)=_
  rw [sums]; omega

theorem matching_moments (R : BarReferences) (A : AtomicCoordinates R) (k : Nat) :
    let m:=fun a=>JetLaurent.atHeight (Circuits.coordinate (matchSigned k) [] a) 0
    let s:=completeWords (boundary k).length
    let f:=sum s m
    let sq:=sum s (fun a=>prod (m a) (m a))
    f.constant=1 ∧ f.linear=3*((k:Int)+2)+3 ∧ sq=⟨1,0,3*((k:Int)+2)+3⟩ := by
  have changeBasis (sq : Bool) :
      sum (completeWords (boundary k).length) (fun a=>diagonal (JetLaurent.atHeight (Circuits.coordinate (matchSigned k) [] a) 0) sq)=
      sum (labels (family k)) (fun w => diagonal (cupWord (family k) w) sq) := by
    rw [perm_sum _ (signed_basis k).symm,sum_map]
    apply sum_eq; intro w hw
    obtain ⟨u,us,z,rfl,hu,hs,hz,rfl⟩:=full_shape k w hw
    have form : actualWord (u::(us++[z]))=outerWord u us z := by simp [actualWord]
    rw [form]
    exact congrArg (fun r=>diagonal r sq) (signed_matching_word R A u us z hu hs hz).2
  have h:=cup_raw (family k)
  dsimp only at h ⊢
  rw [←changeBasis false,←changeBasis true,flower_cups] at h
  simpa only [diagonal,Bool.false_eq_true,if_false,if_true,Int.natCast_add,Int.natCast_mul,Int.cast_ofNat_Int] using h

def subtract (a b : Jet) : Jet := ⟨a.1-b.1,a.2-b.2,a.3-b.3⟩
def correctedSigned (k : Nat) : Circuit [] (boundary k) := .add (signed k) (.neg (matchSigned k))
def correction (k : Nat) (w : WebMu.Word) :=
  JetLaurent.atHeight (Circuits.coordinate (correctedSigned k) [] w) 0

private theorem difference (k : Nat) (w : WebMu.Word) (d : Int) :
    Algebra.coefficient (Circuits.coordinate (correctedSigned k) [] w) d =
    Algebra.coefficient (Circuits.coordinate (signed k) [] w) d-
    Algebra.coefficient (Circuits.coordinate (matchSigned k) [] w) d := by
  simp only [Circuits.coordinate,correctedSigned,realization_eval_add,realization_eval_neg,
    ←Bar.ofList_neg,Algebra.coefficient_add,Algebra.coefficient_ofList,Algebra.coeff_neg,Int.sub_eq_add_neg]

private theorem jet_diff (k : Nat) (w : WebMu.Word) : correction k w=
    subtract (JetLaurent.atHeight (Circuits.coordinate (signed k) [] w) 0)
      (JetLaurent.atHeight (Circuits.coordinate (matchSigned k) [] w) 0) := by
  simp [correction,JetLaurent.atHeight,subtract,difference]

def polar (ww wr rr : Jet) := plus (subtract (subtract ww wr) wr) rr

private theorem difference_sum {α} (xs : List α) (f g : α→Jet) :
    sum xs (fun a=>subtract (f a) (g a))=subtract (sum xs f) (sum xs g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [sum]; rw [ih]; simp only [plus,subtract,Jet.mk.injEq]; omega

private theorem polarization_sum {α} (xs : List α) (f g : α→Jet) :
    sum xs (fun a=>prod (subtract (f a) (g a)) (subtract (f a) (g a)))=
    polar (sum xs (fun a=>prod (f a) (f a))) (sum xs (fun a=>prod (f a) (g a))) (sum xs (fun a=>prod (g a) (g a))) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [sum]; rw [ih]; simp only [polar,plus,subtract,prod,Jet.mk.injEq]; constructor <;> grind

theorem signed_correction (R : BarReferences) (A : AtomicCoordinates R) (k : Nat) :
    let basis:=completeWords (boundary k).length
    let m:=sum basis (correction k)
    let norm:=sum basis (fun a=>prod (correction k a) (correction k a))
    m.constant=1 ∧ m.linear=169*3^k+9*((k:Int)+2)-2-(3*((k:Int)+2)+3) ∧
    norm.constant=1 ∧ norm.quadratic=169*3^k+9*((k:Int)+2)-2-(3*((k:Int)+2)+3) := by
  have h:=physical_moments R A k
  have c:=matching_moments R A k
  dsimp only at h c ⊢
  let w:=fun a=>JetLaurent.atHeight (Circuits.coordinate (signed k) [] a) 0
  let r:=fun a=>JetLaurent.atHeight (Circuits.coordinate (matchSigned k) [] a) 0
  have re : correction k=fun a=>subtract (w a) (r a) := funext (jet_diff k)
  rw [re,difference_sum,polarization_sum]
  change (sum _ w).constant=2 ∧ (sum _ w).linear=_ ∧ (sum _ (fun a=>prod (w a) (w a))).constant=_ ∧
      (sum _ (fun a=>prod (w a) (w a))).quadratic=_ ∧ (sum _ (fun a=>prod (w a) (r a))).constant=_ ∧
      (sum _ (fun a=>prod (w a) (r a))).quadratic=_ at h
  change (sum _ r).constant=1 ∧ (sum _ r).linear=_ ∧ (sum _ (fun a=>prod (r a) (r a)))=_ at c
  obtain ⟨w0,w1,ww0,ww2,wr0,wr2⟩:=h
  obtain ⟨r0,r1,rr⟩:=c
  simp only [polar,plus,subtract,rr,w0,w1,ww0,ww2,wr0,wr2,r0,r1]
  exact ⟨by decide,trivial,by decide,by omega⟩

end MuThree.StripMass.ColoredWords
