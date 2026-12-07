import Applications.DualRSK
import Applications.LayeredFlags

/-! Standardizing equal block labels from top to bottom recovers each
entry of both arrays of Lemma 4B.1. The proof counts, at the actual
box for x, precisely the entries 1,...,x of the permutation. -/
namespace MuThree.Application.DualRSK
open MuThree.FlagLabels

private theorem singleton_label {π : ℕ→ℕ} {r : List ℕ} (sorted : r.Pairwise (fun a b=>π a<π b))
    (t : ℕ) : r.countP (fun a=>decide (π a=t)) = if t∈r.map π then 1 else 0 := by
  have nd : (r.map π).Nodup :=
    (List.pairwise_map.mpr sorted : (r.map π).Pairwise (·<·)).imp (fun h=>Nat.ne_of_lt h)
  have eqn := List.count_eq_of_nodup (a:=t) nd
  simpa [List.count_eq_countP,List.countP_map,Function.comp_def] using eqn

private theorem label_total {π : ℕ→ℕ} (T : List (List ℕ)) (ok : rows π T) (u : ℕ) :
    onLetter (T.map (List.map π)) (T.map (List.map π)).length u =
      T.flatten.countP (fun a=>decide (π a=u+1)) := by
  simp only [onLetter,List.take_length]
  induction T with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨rr,_,r⟩ := ok
    simp only [List.map_cons,List.flatten_cons,List.countP_append,singleton_label rr]
    rw [List.filter_cons]
    split <;> simp_all [ih r,Nat.add_comm]

private theorem prior {π : ℕ→ℕ} (T : List (List ℕ)) (ok : rows π T)
    (positive : ∀x∈T.flatten,0<π x) (u : ℕ) :
    previous (T.map (List.map π)) u=T.flatten.countP (fun y=>decide (π y≤u)) := by
  induction u with
  | zero =>
    rw [previous]
    symm
    apply List.countP_eq_zero.mpr
    intro a ha; simp only [decide_eq_true_eq]; have := positive a ha; omega
  | succ u ih =>
    rw [previous,ih,label_total T ok]
    generalize T.flatten=xs
    induction xs with
    | nil => rfl
    | cons a xs rec =>
      simp only [List.countP_cons,decide_eq_true_eq]
      split_ifs <;> omega

private theorem uniquely_in_row {π : ℕ→ℕ} {r : List ℕ} (sorted : r.Pairwise (fun a b=>π a<π b))
    {a b} (ha : a∈r) (hb : b∈r) (eqn : π a=π b) : a=b := by
  induction r with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    by_cases ea : a=x
    · subst a
      rcases List.mem_cons.mp hb with eb|bt
      · exact eb.symm
      · exact False.elim ((head _ bt).ne eqn)
    · have atail := (List.mem_cons.mp ha).resolve_left ea
      by_cases eb : b=x
      · subst b
        exact False.elim ((head _ atail).ne eqn.symm)
      · exact ih tail atail ((List.mem_cons.mp hb).resolve_left eb)

private theorem ties {π : ℕ→ℕ} (T : List (List ℕ)) (ok : rows π T)
    (i : ℕ) (hi : i<T.length) (x : ℕ) (hx : x∈T[i]) (pos : 0<π x) :
    onLetter (T.map (List.map π)) (i+1) (π x-1)=
      T.flatten.countP (fun y=>decide (π y=π x ∧ y≤x)) := by
  have plus : π x-1+1=π x := by omega
  induction T generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
    obtain ⟨sorted,earlier,later⟩ := ok
    cases i with
    | zero =>
      change x∈r at hx
      have stop : rs.flatten.countP (fun y=>decide (π y=π x ∧ y≤x))=0 := by
        apply List.countP_eq_zero.mpr
        intro y hy
        simp only [decide_eq_true_eq,not_and]
        intro eqn; exact Nat.not_le_of_lt (earlier x hx y hy eqn.symm)
      have yes : π x∈r.map π := List.mem_map.mpr ⟨x,hx,rfl⟩
      have same := List.countP_congr (l:=r) (p:=fun y=>decide (π y=π x ∧ y≤x))
        (q:=fun y=>decide (π y=π x)) (by
          intro a ha; simp only [decide_eq_true_eq]
          exact ⟨And.left,fun e=>⟨e,(uniquely_in_row sorted ha hx e).le⟩⟩)
      simp only [List.flatten_cons,List.countP_append,stop,same,singleton_label sorted,if_pos yes,Nat.add_zero]
      simp [onLetter,plus,yes]
    | succ i =>
      have hi' : i<rs.length := by simpa using hi
      change x∈rs[i] at hx
      have mem : x∈rs.flatten := List.mem_flatten.mpr ⟨rs[i],List.getElem_mem _,hx⟩
      have eqn := ih later i hi' hx
      have same := List.countP_congr (l:=r) (p:=fun y=>decide (π y=π x ∧ y≤x))
        (q:=fun y=>decide (π y=π x)) (by
          intro a ha; simp only [decide_eq_true_eq]
          exact ⟨And.left,fun e=>⟨e,(earlier a ha x mem e).le⟩⟩)
      simp only [onLetter,List.map_cons,List.take_succ_cons,List.flatten_cons,List.countP_append,
        same,singleton_label sorted,plus,List.filter_cons] at eqn ⊢
      split <;> simp_all +arith

private theorem prefix_numbers (d x : ℕ) :
    (List.range' 1 d).countP (fun y=>decide (y≤x))=min d x := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range'_concat,List.countP_append,ih]
    simp only [one_mul,List.countP_cons,List.countP_nil,zero_add,decide_eq_true_eq]
    split <;> omega

/-- Monotonicity is needed only on the numerical entries in the
rectangle. The entries may contain repeated block labels but every
number in 1,...,D occurs once. -/
theorem standardization {π : ℕ→ℕ} {T : List (List ℕ)} {D : ℕ}
    (ok : rows π T) (perm : T.flatten.Perm (List.range' 1 D))
    (mono : ∀ a∈T.flatten,∀ b∈T.flatten,a≤b → π a≤π b)
    (positive : ∀a∈T.flatten,0<π a) :
    standardized (T.map (List.map π))=T := by
  apply List.ext_getElem
  · simp [standardized]
  · intro i hi ti
    simp only [standardized,List.getElem_map,List.getElem_zipIdx,Nat.zero_add]
    apply List.ext_getElem
    · simp
    · intro j hj tj
      simp only [List.getElem_map]
      let x := T[i][j]
      have rx : x∈T[i] := List.getElem_mem _
      have mem := List.mem_flatten.mpr ⟨T[i],List.getElem_mem _,rx⟩
      have p := positive x mem
      have bound : x≤D := by
        obtain ⟨q,hq,eqn⟩ := List.mem_range'.mp (perm.mem_iff.mp mem)
        omega
      change previous _ (π x-1)+onLetter _ (i+1) (π x-1)=x
      rw [prior T ok positive,ties T ok i ti x rx p]
      have splitCount (xs : List ℕ) (inT : ∀a∈xs,a∈T.flatten) :
          xs.countP (fun y=>decide (π y≤π x-1)) + xs.countP (fun y=>decide (π y=π x ∧ y≤x)) =
          xs.countP (fun y=>decide (y≤x)) := by
        induction xs with
        | nil => rfl
        | cons y ys ih =>
          have my := inT y (by simp)
          have rest := ih (fun a h=>inT a (by simp [h]))
          have c₁ := mono y my x mem
          have c₂ := mono x mem y my
          simp only [List.countP_cons,decide_eq_true_eq]
          split_ifs <;> omega
      rw [splitCount _ (fun _ h=>h),List.Perm.countP_eq _ perm,prefix_numbers,Nat.min_eq_right bound]

theorem permutation_of_triples_list {D : ℕ} {x : Equiv.Perm (Fin D)}
    (labels : List.ofFn (fun i : Fin D => (x i).val+1)=reversedTriples D) :
    x=Layered.triples D := by
  apply Equiv.ext
  intro i
  apply Fin.ext
  have h := labels.trans (Layered.oneLine_triples D).symm
  have compare := congrArg (fun l : List ℕ=>l[i.val]?) h
  simpa [List.getElem?_ofFn,i.isLt] using compare

end MuThree.Application.DualRSK
