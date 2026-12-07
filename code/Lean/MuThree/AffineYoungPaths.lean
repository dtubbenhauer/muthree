import MuThree.AffineSchur

namespace MuThree.Affine.Band

def addable (s : Shape) (r : Nat) := r=0 ∨ s r<s (r-1)
instance (s : Shape) (r : Nat) : Decidable (addable s r) := inferInstanceAs (Decidable (_ ∨ _))
def extendRow (s : Shape) (r : Nat) : Shape := fun j=>s j+if j=r then 1 else 0
def addRows (s : Shape) (n : Nat) := (List.range n).filter (fun r=>addable s r)

def paths (n : Nat) (s : Shape) : Nat→List Shape
  | 0 => [s]
  | t+1 => (addRows s n).flatMap fun r=>paths n (extendRow s r) t

theorem extend_partition (part : partition u) (h : addable u r) : partition (extendRow u r) := by
  obtain ⟨max,tail⟩ := part.2
  refine ⟨?_,max+r+1,?_⟩
  · intro j
    have dec := part.1 j
    by_cases e : j+1=r
    · have up : u (j+1)<u j := by rcases h with z|up;omega;simpa [←e] using up
      subst r
      simp [extendRow];omega
    · simp [extendRow,e];split <;> omega
  · intro j hj;simp [extendRow,tail j (by omega),show j≠r by omega]

theorem extend_area (u : Shape) (n r : Nat) : area (extendRow u r) n=area u n+if r<n then 1 else 0 := by
  induction n with
  | zero => simp [area]
  | succ n ih =>
    rw [area,area,ih]
    by_cases a : r<n <;> by_cases b : n=r <;> by_cases c : r<n+1 <;> simp [a,b,c,extendRow] <;> omega

theorem path_data (p : partition s) (len : fits s n) {u : Shape} (hit : u∈paths n s t) :
    partition u ∧ fits u n ∧ area u n=area s n+t := by
  induction t generalizing s with
  | zero =>
    have e : u=s := by simpa [paths] using hit
    simp [e,p,len]
  | succ t ih =>
    obtain ⟨r,hr,next⟩ := List.mem_flatMap.mp hit
    obtain ⟨inside,legal⟩ := List.mem_filter.mp hr
    have cap := List.mem_range.mp inside
    have ext := extend_partition p (by simpa using legal)
    have bound : fits (extendRow s r) n := by intro i hi;simp [extendRow,len _ hi,show i≠r by omega]
    obtain ⟨part,fit,size⟩ := ih ext bound next
    rw [extend_area,if_pos cap] at size
    exact ⟨part,fit,by omega⟩

private theorem gamma_addable (hm : 2≤m) (r : Nat) (hr : r≤m) : addable (gamma m) r ↔ r≠1 := by
  simp only [addable,gamma]
  by_cases z : r=0 <;> by_cases a : r=1 <;> by_cases b : r-1=0 <;> simp [z,a,b] <;> omega

private theorem successor_addable (_hm : 2≤m) (i : Nat) (hi : i≤m) (active : i≠1)
    (r : Nat) (hr : r≤m) :
    addable (extendRow (gamma m) i) r ↔ i=0 ∨ (r≠1 ∧ r≠i) := by
  by_cases z : r=0
  · subst r;by_cases q : i=0 <;> simp [addable,q,Ne.symm]
  by_cases one : r=1
  · subst r
    by_cases q : i=0
    · subst i;simp [addable,extendRow,gamma]
    · simp [addable,extendRow,gamma,Ne.symm active,Ne.symm q,q]
  have prev : r-1≠0 := by omega
  have slope : m-(r-1)=(m-r)+1 := by omega
  simp only [addable,extendRow,gamma,if_neg z,if_neg prev,slope]
  by_cases same : r=i <;> by_cases near : r-1=i <;> simp only [if_pos,same,near,z] <;> simp_all <;> omega

private theorem range_one (k n : Nat) : (List.range n).countP (fun j=>j=k)=if k<n then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.countP_append,ih]
    simp only [List.countP_cons,List.countP_nil,decide_eq_true_eq,Nat.zero_add]
    by_cases a : k<n <;> by_cases b : n=k <;> by_cases c : k<n+1 <;> simp [a,b,c] <;> omega

private theorem count_complement (xs : List α) (P : α→Bool) :
    xs.countP P + xs.countP (fun x=>!(P x))=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : P x <;> simp [h] <;> omega

private theorem range_two (p q n : Nat) (ne : p≠q) :
    (List.range n).countP (fun j=>j=p ∨ j=q) = (if p<n then 1 else 0)+(if q<n then 1 else 0) := by
  have split (xs : List Nat) : xs.countP (fun j=>j=p ∨ j=q) =
      xs.countP (fun j=>j=p)+xs.countP (fun j=>j=q) := by
    induction xs with
    | nil => rfl
    | cons j xs ih =>
      simp only [List.countP_cons,decide_eq_true_eq,ih];by_cases a : j=p <;> by_cases b : j=q <;> simp only [a,b,or_true,or_false,ne,Ne.symm ne,if_true,if_false] <;> omega
  rw [split,range_one,range_one]

private theorem true_count (xs : List α) : xs.countP (fun _=>true)=xs.length := by simp

theorem first_rows (hm : 2≤m) : (addRows (gamma m) (m+1)).length=m := by
  have eq : (List.range (m+1)).countP (fun j=>addable (gamma m) j)=(List.range (m+1)).countP (fun j=>!(decide (j=1))) := by
    apply List.countP_congr
    intro j hj; have := List.mem_range.mp hj
    simp [gamma_addable hm j (by omega)]
  have sum := count_complement (List.range (m+1)) (fun j=>decide (j=1))
  rw [range_one,if_pos (by omega),List.length_range] at sum
  rw [addRows,←List.countP_eq_length_filter,eq];omega

private theorem second_rows (hm : 2≤m) (i : Nat) (cap : i≤m) (good : i≠1) :
    (addRows (extendRow (gamma m) i) (m+1)).length=if i=0 then m+1 else m-1 := by
  rw [addRows,←List.countP_eq_length_filter]
  by_cases z : i=0
  · rw [if_pos z]
    calc _ = (List.range (m+1)).countP (fun _=>true) := ?_
         _ = m+1 := by simp
    apply List.countP_congr
    intro j hj;have := List.mem_range.mp hj
    simp only [decide_eq_true_eq,show addable (extendRow (gamma m) i) j from (successor_addable hm i cap good j (by omega)).mpr (Or.inl z)]
  · have eq : (List.range (m+1)).countP (fun r=>addable (extendRow (gamma m) i) r)=
        (List.range (m+1)).countP (fun j=>!(decide (j=1 ∨ j=i))) := by
      apply List.countP_congr
      intro j hj;have := List.mem_range.mp hj
      simp [successor_addable hm i cap good j (by omega),z]
    have sum := count_complement (List.range (m+1)) (fun j=>decide (j=1 ∨ j=i))
    rw [range_two 1 i _ (Ne.symm good),if_pos (by omega),if_pos (by omega),List.length_range] at sum
    rw [eq,if_neg z];omega

theorem one_path_length (u : Shape) (n : Nat) : (paths n u 1).length=(addRows u n).length := by
  rw [paths,flat_uniform _ _ 1 (by intro i _;simp [paths]),Nat.mul_one]

theorem short_paths (m : Nat) (hm : 2≤m) :
    (paths (m+1) (gamma m) 0).length=1 ∧ (paths (m+1) (gamma m) 1).length=m ∧
    (paths (m+1) (gamma m) 2).length=m*(m-1)+2 := by
  refine ⟨rfl,(one_path_length _ _).trans (first_rows hm),?_⟩
  let rows := addRows (gamma m) (m+1)
  have count (xs : List Nat) (incl : ∀i∈xs,i∈rows) :
      (xs.flatMap (fun i=>paths (m+1) (extendRow (gamma m) i) 1)).length=
        xs.length*(m-1)+2*xs.countP (fun i=>i=0) := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      have ⟨hr,act⟩ := List.mem_filter.mp (incl i (by simp))
      have cap := List.mem_range.mp hr
      have good := (gamma_addable hm i (by omega)).mp (by simpa using act)
      simp only [List.flatMap_cons,List.length_append,one_path_length,second_rows hm i (by omega) good,
        ih (fun j h=>incl _ (List.mem_cons_of_mem _ h)),List.length_cons,Nat.add_mul,Nat.one_mul,List.countP_cons,decide_eq_true_eq]
      split <;> omega
  have eq : rows.countP (fun i=>i=0)=(List.range (m+1)).countP (fun i=>i=0) := by
    simp only [rows,addRows,List.countP_filter]
    apply List.countP_congr
    intro i _;by_cases z : i=0 <;> simp [z,addable]
  rw [paths,count rows (fun _ h=>h),eq,range_one,if_pos (by omega)]
  change (addRows (gamma m) (m+1)).length*(m-1)+_=_
  rw [first_rows hm]

end MuThree.Affine.Band
