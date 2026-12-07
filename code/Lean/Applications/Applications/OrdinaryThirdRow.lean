import Applications.OrdinaryCutDepth
import Applications.FlagKwon

/-! The unnumbered remark at main.tex 1688–1699. For every genuine
clockwise numbering of the physical chain and every marking, the third
row of the upper permutation's ordinary insertion tableau has at least
ceil((n-1)/6) boxes. The per-leg published depth reading and the general
two-flag RSK interpretation are kept separate from all numerical bounds. -/
noncomputable section
namespace MuThree.Application.OrdinaryThirdRow
open OrdinaryCutWindow OrdinaryCutDepth FlagKwon FlagKwonCoordinates
open MuThree.FlagLabels WebMu.Revised.RSKBumping

variable {ms:List Bool} {B:Cut ms} {U:Dual B} {rev:Bool}
def col (T:Rectangle r 3) (j:Fin 3) := T.cols[j.val]'(by rw [T.width];exact j.isLt)

structure Russell (U:Dual B) (rev:Bool) (T:Rectangle (arcs ms) 3) : Prop where
  rule (a:Index ms) (j:Fin 3) :
    (if a.val+1∈col T j then 1 else 0)=boxAt U rev a.val j

def seen (r:ℕ) (c:List ℕ) := ((List.range' 1 r).filter (fun j=>j∈c)).length

private theorem label_count (T:Rectangle (arcs ms) 3) (R:Russell U rev T) (j:Fin 3) (k:ℕ) (bound:k≤legs ms) :
    seen k (col T j)=height U rev k j := by
  induction k with
  | zero=>simp [seen,height]
  | succ k ih=>
    have inside:k<legs ms:=by omega
    have e:=R.rule ⟨k,inside⟩ j
    change (if k+1∈col T j then 1 else 0)=boxAt U rev k j at e
    have appended:List.range' 1 (k+1)=List.range' 1 k++[k+1]:=by
      rw [←List.range'_append_1 (s:=1) (m:=k) (n:=1)]
      simp [Nat.add_comm]
    rw [show height U rev (k+1) j=height U rev k j+boxAt U rev k j from Finset.sum_range_succ _ _,←ih (by omega),←e]
    unfold seen;rw [appended,List.filter_append,List.length_append]
    by_cases hit:k+1∈col T j <;> simp [hit]

private theorem missing_sum (r:ℕ) (c:List ℕ) : (missing r c).length+seen r c=r := by
  have split := List.length_eq_length_filter_add (l:=List.range' 1 r) (fun a=>decide (a∈c))
  simpa [missing,seen,Nat.add_comm] using split.symm

private theorem seen_slots (r:ℕ) (c:List ℕ) (nd:c.Nodup) (positive:∀k∈c,0<k) :
    seen r c=(c.filter (fun k=>k≤r)).length := by
  apply List.Perm.length_eq
  apply List.perm_iff_count.mpr
  intro k
  rw [List.Nodup.count ((List.nodup_range' 1).filter _),List.Nodup.count (nd.filter _)]
  have mem:(k∈(List.range' 1 r).filter (fun j=>j∈c)) ↔ k∈c.filter (fun a=>a≤r):=by
    simp only [List.mem_filter,decide_eq_true_eq,List.mem_range']
    constructor
    · rintro ⟨⟨a,ha,eq⟩,inside⟩;exact ⟨inside,by omega⟩
    · rintro ⟨inside,small⟩;have pos:=positive k inside;exact ⟨⟨k-1,by omega,by omega⟩,inside⟩
  simp only [mem]

private theorem ordered_counts (r:ℕ) (a b:List ℕ) (len:a.length=b.length)
    (le:∀ i x y:ℕ,a[i]?=some x → b[i]?=some y → x≤y) :
    (b.filter (fun y=>y≤r)).length≤(a.filter (fun x=>x≤r)).length := by
  induction a generalizing b with
  | nil=>have := List.length_eq_zero_iff.mp len.symm;subst b;simp
  | cons x a ih=>
    cases b with
    | nil=>simp at len
    | cons y b=>
      have top:=le 0 x y rfl rfl
      have tail:=ih b (by simpa using len) (fun i u v=>le (i+1) u v)
      by_cases hx:x≤r <;> by_cases hy:y≤r <;> simp [hx,hy] <;> omega

private theorem seen_order (T:Rectangle r 3) {a b:Fin 3} (before:a.val<b.val) :
    seen r (col T b)≤seen r (col T a) := by
  have member (i:Fin 3) : col T i∈T.cols:=List.getElem_mem _
  have rep (i:Fin 3) : seen r (col T i)=((col T i).filter (fun k=>k≤r)).length:=
    seen_slots r _ (T.order _ (member _)).nodup (fun k mk=>(T.alphabet _ (member _) k mk).1)
  rw [rep,rep]
  exact ordered_counts _ _ _ ((T.height _ (member a)).trans (T.height _ (member b)).symm)
    (List.pairwise_iff_getElem.mp T.rowOrder a.val b.val (by rw [T.width];omega) (by rw [T.width];omega) before)

private theorem three_columns (T:Rectangle r 3) : T.cols=[col T 0,col T 1,col T 2] := by
  apply List.ext_getElem?
  intro i
  by_cases small:i<3
  · interval_cases i <;> simp [col,List.getElem?_eq_getElem (show 0<T.cols.length by rw [T.width];decide),
        List.getElem?_eq_getElem (show 1<T.cols.length by rw [T.width];decide),
        List.getElem?_eq_getElem (show 2<T.cols.length by rw [T.width];decide)]
  · rw [List.getElem?_eq_none (by rw [T.width];omega),List.getElem?_eq_none (by simp;omega)]

/-- Both the canonical flag dimension and the maximal/minimal original
column heights, with the shortest-dual-path difference read from the
actual per-leg rule. -/
theorem numerical (T:Rectangle (arcs ms) 3) (R:Russell U rev T) :
    let c:=fun j=>seen (arcs ms) (col T j)
    let t:=(missing (arcs ms) (col T 0)).length
    let h:=depth U (arcs ms)
    (c 0:ℤ)-c 2=h ∧ h≤2*(ms.length+2) ∧ D B rev≤3*t+2*h ∧ (ms.length+5)/6≤t := by
  let r:=arcs ms
  have within:r≤legs ms:=by unfold legs;omega
  have counts (j:Fin 3):seen r (col T j)=height U rev r j:= label_count _ R j _ within
  have e:=height_depth U rev r;rw [←counts,←counts] at e
  have total:=content_at_half U rev;change height U rev r 0+height U rev r 1+height U rev r 2=r+_ at total
  rw [←counts,←counts,←counts] at total
  have bounds:=bounded U r
  have monotone:=seen_order T (a:=1) (b:=2) (by decide)
  have size:=missing_sum r (col T 0)
  have dimBound:=dimension B rev
  have dim:D B rev=3*r-(r+(twos B rev).card):=by unfold D;rw [sum_weights]
  dsimp only
  refine ⟨e,bounds,?_,?_⟩
  · change D B rev≤3*(missing r (col T 0)).length+2*depth U r
    change seen r (col T 2)≤seen r (col T 1) at monotone
    omega
  · change (ms.length+5)/6≤(missing r (col T 0)).length
    change seen r (col T 2)≤seen r (col T 1) at monotone
    change 3*r≤2*D B rev+2 at dimBound
    have rr:r=3*(ms.length+2):=rfl
    omega

/-- The third row, including the convention of zero boxes if absent. -/
def third (rows:List (List ℕ)) := (rows[2]?.getD []).length

theorem every_cut (nontrivial:1≤ms.length) (T:Rectangle (arcs ms) 3) (R:Russell U rev T)
    {flagDimension:ℕ} (G:Orbit T flagDimension) (S:Schensted) :
    (ms.length+5)/6≤third (computation (FlagLongest.word G.w)).p := by
  let r:=arcs ms
  have t:=(numerical T R).2.2.2
  have positive:0<(missing r (col T 0)).length:=by
    change (ms.length+5)/6≤(missing r (col T 0)).length at t;omega
  have nonemptyRows (j:Fin 3) : (missing r (col T j)).isEmpty=false:=by
    have small:seen r (col T j)≤seen r (col T 0):=by
      by_cases zero:j=0
      · subst j;exact Nat.le_refl _
      · apply seen_order T;have nz:j.val≠0:=fun bad=>zero (Fin.ext bad);omega
    have first:=missing_sum r (col T 0);have last:=missing_sum r (col T j)
    exact List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_length_pos (by omega))
  have boxes:=congrArg WebMu.Revised.RSKBumping.State.p (FlagKwon.arrays T G S).1
  change (computation (FlagLongest.word G.w)).p=standardized (rawRows false r T.cols) at boxes
  rw [boxes]
  have rows:rawRows false r T.cols=[missing r (col T 2),missing r (col T 1),missing r (col T 0)] := by
    rw [←(transformed r T.cols).1]
    unfold lowTable;conv_lhs=>rw [three_columns T]
    simp [nonemptyRows]
  rw [rows]
  change _≤(List.map _ (missing r (col T 0))).length
  simpa only [List.length_map] using t

end MuThree.Application.OrdinaryThirdRow
