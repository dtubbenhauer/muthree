import MuThree.AffineBandPerms

namespace MuThree.Affine.Band

/-- Columns are zero-based. A box (r,s) of the band has actual column
γ_r+s, with the duplicated top row in γ=(m−1,m−1,m−2,…,1). -/
def gamma (m r : Nat) := if r=0 then m-1 else m-r
abbrev Box (m h : Nat) := Fin m × Fin h

def col (x : Box m h) := gamma m x.1.val+x.2.val
def layer (x : Box m h) := x.2.val + if x.1.val=0 then 0 else 1

private theorem diagonal (hm : 2≤m) (x : Box m h) : x.1.val+col x=m-1+layer x := by
  simp only [col,gamma,layer]
  by_cases z : x.1.val=0 <;> simp [z] <;> omega

def Standard (m h : Nat) (T : Box m h→Nat) : Prop :=
  (∀x,T x<m*h) ∧ (∀x y,T x=T y → x=y) ∧
  (∀x y,x.1=y.1 → col x<col y → T x<T y) ∧
  (∀x y,x.1.val<y.1.val → col x=col y → T x<T y)

def mid (xs : List (Ordering m)) (j : Nat) : Ordering m := xs[j]?.getD id

def pos (hm : 2≤m) (xs : List (Ordering m)) (last : Ordering (m-1)) (x : Box m h) : Nat :=
  if layer x=h then (last ⟨x.1.val-1,by omega⟩).val else (mid xs (layer x-1) x.1).val

def label (hm : 2≤m) (xs : List (Ordering m)) (last : Ordering (m-1)) (x : Box m h) : Nat :=
  if layer x=0 then 0 else 1+(layer x-1)*m+pos hm xs last x

private theorem layer_bound (x : Box m h) : layer x≤h := by unfold layer; split <;> omega

private theorem first_box (x : Box m h) (z : layer x=0) : x.1.val=0 ∧ x.2.val=0 := by
  unfold layer at z;split at z <;> omega

private theorem last_row_pos (x : Box m h) (last : layer x=h) : 0<x.1.val := by
  unfold layer at last;split at last <;> omega

private theorem layerOrder (hm : 2≤m) (xs : List (Ordering m)) (last : Ordering (m-1))
    (x y : Box m h) (lt : layer x<layer y) : label hm xs last x<label hm xs last y := by
  have poslt : pos hm xs last x<m := by unfold pos;split <;> omega
  have ypositive : layer y≠0 := by omega
  by_cases zx : layer x=0
  · simp [label,zx,ypositive];omega
  · have le := Nat.mul_le_mul_right m (show layer x≤layer y-1 by omega)
    have grow : (layer x-1)*m+m=layer x*m := by rw [←Nat.add_one_mul];congr 1;omega
    simp only [label,if_neg zx,if_neg ypositive];omega

private theorem label_inj (hm : 2≤m) (xs : List (Ordering m)) (last : Ordering (m-1))
    (hx : xs∈middleOrders m (h-1)) (hl : last∈orders (m-1)) (x y : Box m h)
    (eq : label hm xs last x=label hm xs last y) : x=y := by
  have d : layer x=layer y := by
    by_cases a : layer x<layer y
    · have := layerOrder hm xs last x y a;omega
    · by_cases b : layer y<layer x
      · have := layerOrder hm xs last y x b;omega
      · omega
  by_cases z : layer x=0
  · have u := first_box x z
    have v := first_box y (d ▸ z)
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · have zy : layer y≠0 := by omega
    have spots : pos hm xs last x=pos hm xs last y := by simpa [label,z,zy,d] using eq
    have row : x.1=y.1 := by
      by_cases bot : layer x=h
      · have by' : layer y=h := by omega
        have u := last_row_pos x bot
        have v := last_row_pos y by'
        simp only [pos,if_pos bot,if_pos by'] at spots
        have ei := order_injective hl (Fin.ext spots)
        have ev := congrArg Fin.val ei
        simp only at ev
        exact Fin.ext (by omega)
      · have by' : layer y≠h := by omega
        have ⟨len,mem⟩ := middle_data hx
        have small : layer y-1<xs.length := by have := layer_bound y;omega
        have actual : mid xs (layer y-1)∈orders m := by simp [mid,small,mem _ (List.getElem_mem _)]
        simp only [pos,if_neg by',d] at spots
        exact order_injective actual (Fin.ext spots)
    apply Prod.ext row
    apply Fin.ext
    unfold layer at d;rw [row] at d;omega

theorem band_standard (hm : 2≤m) (hh : 1≤h) (xs : List (Ordering m)) (last : Ordering (m-1))
    (hx : xs∈middleOrders m (h-1)) (hl : last∈orders (m-1)) :
    Standard m h (label hm xs last) := by
  refine ⟨?_,label_inj hm xs last hx hl,?_,?_⟩
  · intro x
    have u := layer_bound x
    have endMult : (h-1)*m+m=m*h := by rw [←Nat.add_one_mul,Nat.sub_add_cancel hh,Nat.mul_comm]
    by_cases z : layer x=0
    · simp [label,z,Nat.mul_pos (by omega : 0<m) hh]
    · simp only [label,if_neg z]
      by_cases b : layer x=h
      · have spot : pos hm xs last x<m-1 := by simp [pos,b]
        rw [b];omega
      · have spot : pos hm xs last x<m := by unfold pos;split <;> omega
        have lim := Nat.mul_le_mul_right m (show layer x≤h-1 by omega)
        have gap : (layer x-1)*m+m=layer x*m := by rw [←Nat.add_one_mul];congr 1;omega
        omega
  · intro x y row c
    apply layerOrder
    have a := diagonal hm x;have b := diagonal hm y
    rw [row] at a;omega
  · intro x y r column
    apply layerOrder
    have a := diagonal hm x;have b := diagonal hm y
    omega

end MuThree.Affine.Band
