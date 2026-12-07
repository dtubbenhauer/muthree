import MuThree.StripColoredFirst

set_option Elab.async false

/-! The physical gray cups supply a scalar eigenvector on their ordered
free letters. Coupling them to the web along those letters gives the
mixed term of the squared complement, for every length. -/
namespace MuThree.StripMass.ColoredWords
open MuThree.StripMass.LocalMoments MuThree.StripMass.Norm MuThree.StripMoments MuThree.StripMass.Circuits
open MuThree.StripMass.Rows

def padded (i : Fin 27) : Fin 729 := pair 0 i

@[simp] private theorem padded_val (i : Fin 27) : (padded i).val=i.val := by simp [padded,pair]

def shortKeys (h : Hist) := h.toList.all (fun t => t.1.2.1<27)

attribute [local irreducible] Norm.byBoundary transfer Norm.product Matching.mixedTransfer

private theorem outside (h : Hist) (valid : shortKeys h=true) (i j : Nat) (hj : 27≤j) :
    read h i j=zero := by
  have empty (e : Int) : h.getD (i,j,e) 0=0 := by
    cases he : h[(i,j,e)]? with
    | none => simp [Std.HashMap.getD_eq_getD_getElem?,he]
    | some v =>
      have mem:=Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr he
      have bad := List.all_eq_true.mp valid ((i,j,e),v) mem
      change decide (j<27)=true at bad; have := of_decide_eq_true bad; omega
  simp [LocalMoments.read,zero,empty]

private theorem zeros {α : Type} (xs : List α) : sum xs (fun _ => zero)=zero := by
  induction xs with | nil => rfl | cons a xs ih => rw [sum,ih]; rfl

private theorem small_rows (h : Hist) (valid : shortKeys h=true) (x : Column) (i : Fin 27) :
    columnJet (applyRows (rowsOf h) x) (padded i)=sum states (fun j => prod (read h i j) (columnJet x (padded j))) := by
  rw [rows_are_matrix_product,pair_sum]
  let f:=fun a : Fin 27 => sum states (fun j => prod (read h (padded i) (pair a j)) (columnJet x (pair a j)))
  have only (a : Fin 27) : f a = if a=0 then f a else zero := by
    by_cases e : a=0
    · rw [if_pos e]
    rw [if_neg e]; unfold f
    apply Eq.trans _ (zeros states)
    apply sum_eq; intro j _
    have pos : 0<a.val := by have neq : a.val≠0 := fun h => e (Fin.ext h); omega
    have large : 27≤(pair a j).val := by change 27≤27*a.val+j.val; omega
    rw [outside h valid _ _ large]; simp [prod,zero]
  change sum states f=_
  rw [sum_eq states (fun a _ => only a),delta_sum states (ranges_distinct _) 0,
    if_pos (show (0:Fin 27)∈states from List.mem_ofFn.mpr ⟨0,rfl⟩)]
  dsimp only [f]
  simp only [show ∀z : Fin 27,(pair 0 z).val=z.val from padded_val,padded_val]
  rfl

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem valid_mat : shortKeys (Matching.mixedTransfer middleCell Matching.middleCups)=true ∧
    shortKeys Matching.leftH=true ∧
    ((ordered Matching.leftH).filterMap capIndex).reverse=(rowsOf Matching.leftH)[0]! := by native_decide

def fragments (n : Nat) : List Frag := List.replicate n .cell ++ [.right]
def tailWeighted (n : Nat) := (fragments n).map (fun f => weightedLayer f true)

private theorem weighted_end (i : Fin 27) :
    linearMass states boundaryState [weightedLayer .right true] i = columnJet Matching.r (padded i) := by
  rw [linearMass]
  let row:=fun j : Fin 27 => sum (layer rightCap).alphabet (fun z => unary .right true z i j)
  change sum states (fun j => prod (row j) (boundaryState j))=_
  have cap : LocalMoments.read Matching.rightH i 0=columnJet Matching.r (padded i) := by
    simp only [LocalMoments.read,columnJet,Matching.r,padded_val]
    rfl
  exact (dot_terminal row).trans ((local_sums .right i 0 i.isLt (by decide)).2.trans cap)

theorem weighted_suffix (n : Nat) (i : Fin 27) :
    linearMass states boundaryState (tailWeighted n) i=columnJet (Matching.it n Matching.r) (padded i) := by
  induction n generalizing i with
  | zero => exact weighted_end i
  | succ n ih =>
    change linearMass states boundaryState (weightedLayer .cell true::tailWeighted n) i=
      columnJet (applyRows (rowsOf (Matching.mixedTransfer middleCell Matching.middleCups)) _) (padded i)
    rw [linearMass,small_rows _ valid_mat.1,funext ih]
    apply sum_eq; intro j _
    exact congrArg (fun t => prod t _) (local_sums .cell i j i.isLt j.isLt).2

private theorem mixed_close (x : Column) : closedJet Matching.leftH x=columnJet (applyRows (rowsOf Matching.leftH) x) 0 := by
  rw [cap_operator,apply_rows_jet]
  change operator _ x=operator (rowsOf Matching.leftH)[(0:Nat)]! x
  rw [←valid_mat.2.2]
  exact perm_sum _ (List.reverse_perm _).symm

theorem weighted_complete (n : Nat) :
    linearMass states boundaryState (weightedLayer .left true::tailWeighted n) 0=closedJet Matching.leftH (Matching.it n Matching.r) := by
  rw [linearMass,mixed_close,show (0:Fin 729)=padded 0 by rfl,small_rows _ valid_mat.2.1]
  rw [funext (weighted_suffix n)]
  apply sum_eq; intro j _
  exact congrArg (fun t => prod t _) (local_sums .left 0 j (by decide) j.isLt).2

def cupWord : List Frag → List Nat → Jet
  | [],[] => one
  | f::fs,z::zs => prod (read ((matchingCoordinates f).getD z ∅) 0 0) (cupWord fs zs)
  | _,_ => zero

private theorem swap_prod (a b c d : Jet) : prod (prod a b) (prod c d)=prod (prod a c) (prod b d) := by
  cases a; cases b; cases c; cases d; simp only [prod,Jet.mk.injEq]; constructor <;> grind

theorem weight_is_product (fs : List Frag) (zs : List Nat) (i : Fin 27) :
    MuThree.StripMoments.coordinate states false boundaryState (fs.map (fun f => weightedLayer f true)) zs i =
      prod (MuThree.StripMoments.coordinate states false boundaryState (fs.map (fun f => layer (fragment f))) zs i) (cupWord fs zs) := by
  induction fs generalizing zs i with
  | nil => cases zs <;> simp [MuThree.StripMoments.coordinate,cupWord,prod,one,zero]
  | cons f fs ih =>
    cases zs with
    | nil => rfl
    | cons z zs =>
      simp only [List.map_cons,MuThree.StripMoments.coordinate,cupWord,Bool.false_eq_true,if_false]
      rw [sum_left]; apply sum_eq; intro j _
      rw [ih]; exact swap_prod _ _ _ _

theorem mixed_word_moments (n : Nat) :
    let fs:=Frag.left::fragments n
    let ls:=fs.map (fun f => weightedLayer f true)
    let s:=sum (words ls) (fun z => prod (MuThree.StripMoments.coordinate states false boundaryState
      (fs.map (fun f => layer (fragment f))) z 0) (cupWord fs z))
    s.constant=1 ∧ s.quadratic=8*((n:Int)+2)+5 := by
  dsimp only
  rw [←funext (fun z => weight_is_product (Frag.left::fragments n) z 0),linear_is_word_sum]
  change (linearMass states boundaryState (weightedLayer .left true::tailWeighted n) 0).constant=_ ∧
    (linearMass states boundaryState (weightedLayer .left true::tailWeighted n) 0).quadratic=_
  rw [weighted_complete]
  exact Matching.all_top_mixed n

end MuThree.StripMass.ColoredWords
