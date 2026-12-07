import MuThree.AffinePairScore
import MuThree.AffineHecke

namespace MuThree.Affine.PairedChoices

private theorem all_up_in (n : Nat) : (fun _ : Fin n=>true)∈bitWords n := by
  induction n with
  | zero => simp [bitWords];funext i;exact Fin.elim0 i
  | succ n ih =>
    apply List.mem_append_right
    apply List.mem_map.mpr
    refine ⟨_,ih,?_⟩
    funext i
    cases i using Fin.cases <;> rfl

private theorem good_count (n : Nat) : (bitWords n).countP (fun b=>¬bad b)=1 := by
  let bs := (bitWords n).filter (fun b=>¬bad b)
  let up := fun _ : Fin n=>true
  have yes : up∈bs := List.mem_filter.mpr ⟨all_up_in _,by simp [up,bad]⟩
  have only (b) (hb : b∈bs) : b=up := by
    have no := (List.mem_filter.mp hb).2
    simp only [decide_eq_true_eq,bad,not_exists] at no
    funext k
    cases e : b k <;> simp_all [up]
  have bot := nodup_subset_length (xs:=[up]) (ys:=bs) (by simp) (by simpa using yes)
  have top := nodup_subset_length (xs:=bs) (ys:=[up]) (List.filter_sublist.nodup (bitWords_nodup n))
    (by intro v hv; simp [only v hv])
  rw [List.countP_eq_length_filter]
  change bs.length=1
  simpa using Nat.le_antisymm top bot

private theorem choices_split (xs : List (Fin n→Bool)) (a b : Nat) :
    Parabolic.sumBy xs (fun v=>if bad v then b else a) =
      xs.countP (fun v=>¬bad v)*a + (xs.length-xs.countP (fun v=>¬bad v))*b := by
  induction xs with
  | nil => simp [Parabolic.sumBy]
  | cons x xs ih =>
    have le := List.countP_le_length (l:=xs) (p:=fun v=>decide (¬bad v))
    have add : xs.length+1-xs.countP (fun v=>¬bad v)=(xs.length-xs.countP (fun v=>¬bad v))+1 := by omega
    by_cases h : bad x
    · simp only [Parabolic.sumBy,ih,List.countP_cons,decide_eq_true_eq,h,not_true_eq_false,if_false,if_true,List.length_cons,Nat.add_zero,add,Nat.add_mul,Nat.one_mul];omega
    · simp only [Parabolic.sumBy,ih,if_neg h,List.countP_cons,decide_eq_true_eq,if_pos h,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_sub_add_right];omega

private theorem flat_counts (xs : List α) (f : α→List β) (p : β→Bool) :
    (xs.flatMap f).countP p = Parabolic.sumBy xs (fun x=>(f x).countP p) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Parabolic.sumBy,ih,List.countP_append]

def histogram (N n j : Nat) := (all_choices n).countP (fun x=>evenCost N x=j)

/-- Coefficient j of ∏_{s=3}^{n+2}(1+(2^{s−2}−1)t^{N−2s}).
This is ordinary multiplication by each displayed two-term factor,
using zero for coefficients below degree zero. -/
def productCoeff (N : Nat) : Nat→Nat→Nat
  | 0,j => if j=0 then 1 else 0
  | n+1,j =>
    let u := N-(2*n+6)
    productCoeff N n j+(2^(n+1)-1)*(if u≤j then productCoeff N n (j-u) else 0)

theorem selection_histogram (N n j : Nat) : histogram N n j=productCoeff N n j := by
  induction n generalizing j with
  | zero => by_cases e : j=0 <;> simp [histogram,all_choices,productCoeff,evenCost,e,Ne.symm]
  | succ n ih =>
    let u := N-(2*n+6)
    let adv := if u≤j then histogram N n (j-u) else 0
    have each (b : Fin (n+1)→Bool) :
        ((all_choices n).map (Selection.row b)).countP (fun x=>evenCost N x=j) =
          if bad b then adv else histogram N n j := by
      rw [List.countP_map]
      by_cases badb : bad b
      · rw [if_pos badb]
        by_cases cut : u≤j
        · simp only [adv,if_pos cut,histogram]
          apply List.countP_congr
          intro x _
          simp [evenCost,badb];change _+u=j ↔ _;omega
        · simp only [adv,if_neg cut]
          rw [List.countP_eq_zero];intro x _
          simp [evenCost,badb];change ¬ _+u=j;omega
      · simp [badb,Function.comp_def,evenCost,histogram]
    change ((bitWords (n+1)).flatMap _).countP _=_
    rw [flat_counts]
    have eq (xs : List (Fin (n+1)→Bool)) :
        Parabolic.sumBy xs (fun b=>((all_choices n).map (Selection.row b)).countP (fun x=>evenCost N x=j)) =
        Parabolic.sumBy xs (fun b=>if bad b then adv else histogram N n j) := by
      induction xs with
      | nil => rfl
      | cons x xs h => simp [Parabolic.sumBy,each]
    rw [eq,choices_split,good_count,bitWords_length]
    simp [adv,productCoeff,ih,u]

/-- Lemma 7C.1, equation (7C.2) coefficient by coefficient for every rank
and degree. Actual distinct semistandard fillings realize every member of
the product family, whose histogram is computed above. -/
theorem charge_product (m : Nat) (hm : 2≤m) (K : Nat→Nat) (nr : NR_charge_formula m K) (j : Nat) :
    (if m*(m-1)≤j then productCoeff (2*m+1) (m-2) (j-m*(m-1)) else 0) ≤ K j := by
  split
  · rename_i hit
    let xs := (all_choices (m-2)).filter (fun x=>evenCost (2*m+1) x=j-m*(m-1))
    let f := fun x : Selection (m-2)=>filling m (paired (choose x))
    have nd : (xs.map f).Nodup := List.pairwise_map.mpr ((List.filter_sublist.nodup (selections_nodup _)).imp
      (fun ne eq=>ne (filling_inj m hm _ _ eq)))
    obtain ⟨ts,_,full,count⟩ := nr j
    have subset (T) (mem : T∈xs.map f) : T∈ts := by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
      have degree := (List.mem_filter.mp hx).2
      simp only [decide_eq_true_eq] at degree
      have val : m*(m-1)+evenCost (2*m+1) x=j := by omega
      exact (full _).mpr (val ▸ selection_charge m hm x)
    have lower := nodup_subset_length nd subset
    rw [List.length_map,count] at lower
    rw [←selection_histogram]
    simpa only [histogram,List.countP_eq_length_filter] using lower
  · omega

def maximumCost (N : Nat) : Nat→Nat
  | 0 => 0
  | n+1 => maximumCost N n+(N-(2*n+6))

def topCount : Nat→Nat
  | 0 => 1
  | n+1 => (2^(n+1)-1)*topCount n

theorem above (N n j : Nat) (large : maximumCost N n<j) : productCoeff N n j=0 := by
  induction n generalizing j with
  | zero => simp [productCoeff,maximumCost] at *; omega
  | succ n ih =>
    simp only [maximumCost] at large
    rw [productCoeff,ih j (by omega),if_pos (by omega),ih _ (by omega)]
    simp

theorem at_top (m n : Nat) (room : n+2≤m) : productCoeff (2*m+1) n (maximumCost (2*m+1) n)=topCount n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let w := 2*m+1-(2*n+6)
    have positive : 0<w := by dsimp [w];omega
    change productCoeff (2*m+1) n (maximumCost (2*m+1) n+w)+(2^(n+1)-1)*
      (if w≤maximumCost (2*m+1) n+w then productCoeff (2*m+1) n (maximumCost (2*m+1) n+w-w) else 0)=_
    rw [above _ _ _ (by omega),if_pos (by omega),Nat.add_sub_cancel,ih (by omega)]
    simp [topCount]

private theorem maximum_eq (m n : Nat) (room : n+2≤m) : maximumCost (2*m+1) n=n*(2*m-4-n) := by
  induction n with
  | zero => simp [maximumCost]
  | succ n ih =>
    rw [maximumCost,ih (by omega)]
    let t := 2*m-4-(n+1)
    have old : 2*m-4-n=t+1 := by dsimp [t];omega
    change n*(2*m-4-n)+(2*m+1-(2*n+6))=(n+1)*t
    rw [old,Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.one_mul]
    dsimp [t];omega

/-- The actual top family coefficient in (7C.2), with its exact product
∏_{j=1}^{m−2}(2^j−1), at the degree d* of Theorem 1E.3. -/
theorem exact_top_lower (m : Nat) (hm : 2≤m) (K : Nat→Nat) (nr : NR_charge_formula m K) :
    topCount (m-2)≤K (m*(m-1)+(m-2)^2) := by
  have h := charge_product m hm K nr (m*(m-1)+(m-2)^2)
  simp only [Nat.le_add_right,if_true,Nat.add_sub_cancel_left] at h
  have e := maximum_eq m (m-2) (by omega)
  rw [show 2*m-4-(m-2)=m-2 by omega,←Nat.pow_two] at e
  rw [←e,at_top _ _ (by omega),e] at h
  exact h

end MuThree.Affine.PairedChoices
