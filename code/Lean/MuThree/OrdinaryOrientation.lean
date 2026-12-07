import MuThree.OrdinaryPlanar

namespace MuThree.OrdinaryPlanar

/-- A connected component in rooted spanning-tree coordinates. Order
vertices from the root outwards. The edge from j+1 to parent j is the
tree edge, and the remaining q edges may have arbitrary endpoints. -/
structure Component (W : Web) where
  n : Nat
  q : Nat
  face : Fin (n+1)→Fin W.bounded.length
  injective : ∀{i j},face i=face j → i=j
  parent : Fin n→Fin (n+1)
  earlier : ∀i,(parent i).val≤i.val
  chord : Fin q → Fin (n+1) × Fin (n+1)

abbrev Signs (n : Nat) := Fin n→Bool

def extended (b : Signs n) (i : Nat) := if h : i<n then b ⟨i,h⟩ else false

def parents (G : Component W) (i : Nat) := if h : i<G.n then (G.parent ⟨i,h⟩).val else 0

def treeSources (p : Nat→Nat) (b : Nat→Bool) : Nat→List Nat
  | 0 => []
  | n+1 => (if b n then n+1 else p n)::treeSources p b n

def sources (G : Component W) (ch : Signs G.q) (tr : Signs G.n) :=
  treeSources (parents G) (extended tr) G.n ++ (List.finRange G.q).map fun i=>
    (if ch i then (G.chord i).1 else (G.chord i).2).val

def perimeter (G : Component W) (i : Fin (G.n+1)) := half (W.bounded[(G.face i).val])

def Fitting (G : Component W) (ch : Signs G.q) (tr : Signs G.n) : Prop :=
  ∀v : Fin (G.n+1),(sources G ch tr).count v.val=perimeter G v-2

noncomputable def count (G : Component W) := by
  classical
  exact ((MuThree.Affine.bitWords G.q).map (fun ch=>
    ((MuThree.Affine.bitWords G.n).filter (fun tr=>Fitting G ch tr)).length)).sum

theorem words_complete (s : Signs n) : s∈MuThree.Affine.bitWords n := by
  induction n with
  | zero => simp [MuThree.Affine.bitWords];funext k; exact Fin.elim0 k
  | succ n ih =>
    let tail : Signs n := fun j=>s j.succ
    have e : MuThree.Affine.prepend (s 0) tail=s := by funext i;cases i using Fin.cases <;> rfl
    have member := List.mem_map.mpr ⟨tail,ih tail,e⟩
    unfold MuThree.Affine.bitWords
    cases h : s 0
    · exact List.mem_append_left _ (h ▸ member)
    · exact List.mem_append_right _ (h ▸ member)

private theorem tree_below (p : Nat→Nat) (earlier : ∀i,p i≤i) (b : Nat→Bool) (n v : Nat)
    (mem : v∈treeSources p b n) : v≤n := by
  induction n with
  | zero => simp [treeSources] at mem
  | succ n ih =>
    rcases List.mem_cons.mp mem with e|h
    · have := earlier n;split at e <;> omega
    · have := ih h;omega

private theorem tree_length (p : Nat→Nat) (b : Nat→Bool) (n : Nat) : (treeSources p b n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [treeSources,ih]

/-- Removing the largest-index leaf uniquely forces the direction of its
one tree edge. Descending through the tree recovers all its bits. -/
theorem tree_determined (p : Nat→Nat) (earlier : ∀i,p i≤i) (a b : Nat→Bool) (n : Nat)
    (same : ∀v≤n,(treeSources p a n).count v=(treeSources p b n).count v) :
    ∀j<n,a j=b j := by
  induction n with
  | zero => omega
  | succ n ih =>
    have zero (f : Nat→Bool) : (treeSources p f n).count (n+1)=0 :=
      List.count_eq_zero.mpr (fun h=>by have := tree_below p earlier f n (n+1) h;omega)
    have atLast := same (n+1) (Nat.le_refl _)
    have ne : p n≠n+1 := by have := earlier n;omega
    have head : a n=b n := by
      cases ha : a n <;> cases hb : b n <;>
        simp [ha,hb,treeSources,zero,ne] at atLast ⊢
    have lower (v : Nat) (hv : v≤n) : (treeSources p a n).count v=(treeSources p b n).count v := by
      have all := same v (by omega)
      simpa [treeSources,List.count_cons,head] using all
    intro j hj
    by_cases e : j=n
    · simpa [e] using head
    · exact ih lower j (by omega)

private theorem parents_earlier (G : Component W) (j : Nat) : parents G j≤j := by
  unfold parents;split
  · exact G.earlier _
  · omega

theorem fitting_unique (G : Component W) (ch : Signs G.q) (x y : Signs G.n)
    (a : Fitting G ch x) (b : Fitting G ch y) : x=y := by
  have same (v : Nat) (hv : v≤G.n) :
      (treeSources (parents G) (extended x) G.n).count v = (treeSources (parents G) (extended y) G.n).count v := by
    have e := (a ⟨v,by omega⟩).trans (b ⟨v,by omega⟩).symm
    simpa [sources] using e
  funext j
  simpa [extended,j.isLt] using tree_determined (parents G) (parents_earlier G) _ _ G.n same j.val j.isLt

theorem count_le_bits (G : Component W) : count G≤2^G.q := by
  classical
  have unit (ch : Signs G.q) : ((MuThree.Affine.bitWords G.n).filter (fun tr=>Fitting G ch tr)).length≤1 := by
    let xs := (MuThree.Affine.bitWords G.n).filter (fun tr=>Fitting G ch tr)
    by_cases has : ∃x,x∈xs
    · obtain ⟨x,hx⟩ := has
      have d : xs.Nodup := List.filter_sublist.nodup (MuThree.Affine.bitWords_nodup G.n)
      have low := MuThree.Affine.nodup_subset_length (xs:=xs) (ys:=[x]) d (fun y hy=>by
        simp [fitting_unique G ch y x (by simpa using (List.mem_filter.mp hy).2) (by simpa using (List.mem_filter.mp hx).2)])
      simpa using low
    · have eq : xs=[] := by cases e : xs with
                            | nil => rfl
                            | cons a as => exact False.elim (has ⟨a,by rw [e];simp⟩)
      change xs.length≤1;simp [eq]
  have sum (bs : List (Signs G.q)) : (bs.map (fun ch=>
      ((MuThree.Affine.bitWords G.n).filter (fun tr=>Fitting G ch tr)).length)).sum ≤ bs.length := by
    induction bs with
    | nil => simp
    | cons b bs ih => have val := unit b; simp only [List.map_cons,List.sum_cons,List.length_cons];omega
  simpa [count,MuThree.Affine.bitWords_length] using sum (MuThree.Affine.bitWords G.q)

def kappa (G : Component W) := ((List.finRange (G.n+1)).map (fun v=>perimeter G v-3)).sum

theorem sum_counts (xs : List Nat) (n : Nat) (inside : ∀x∈xs,x<n) :
    ((List.finRange n).map (fun v=>xs.count v.val)).sum=xs.length := by
  have indicator (x : Nat) (hx : x<n) :
      ((List.finRange n).map (fun v=>if x=v.val then 1 else 0)).sum=1 := by
    have a (l : List (Fin n)) : (l.map (fun v=>if x=v.val then 1 else 0)).sum=l.countP (fun v=>v.val=x) := by
      induction l with
      | nil => rfl
      | cons v l ih =>
        simp only [List.map_cons,List.sum_cons,List.countP_cons,decide_eq_true_eq,ih]
        by_cases e : x=v.val
        · rw [if_pos e,if_pos e.symm];omega
        · rw [if_neg e,if_neg (Ne.symm e)];omega
    rw [a]
    have steps (N : Nat) : (List.range N).countP (fun v=>v=x)=if x<N then 1 else 0 := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [List.range_succ,List.countP_append,ih];simp only [List.countP_cons,List.countP_nil,decide_eq_true_eq,Nat.zero_add]
        by_cases u : x<N <;> by_cases z : N=x <;> by_cases c : x<N+1 <;> simp [u,z,c] <;> omega
    have listed : (List.finRange n).map Fin.val=List.range n := by apply List.ext_getElem <;> simp
    have result := steps n
    rw [←listed,List.countP_map,if_pos hx] at result
    exact result
  have distr (l : List (Fin n)) (f g : Fin n→Nat) : (l.map (fun x=>f x+g x)).sum=(l.map f).sum+(l.map g).sum := by
    induction l with
    | nil => rfl
    | cons v l ih => simp [ih];omega
  induction xs with
  | nil =>
    simp only [List.count_nil,List.length_nil]
    generalize List.finRange n=vs
    induction vs with
    | nil => rfl
    | cons v vs ih => simp [ih]
  | cons x xs ih =>
    have a := indicator x (inside _ (by simp))
    have b := ih (fun v hv=>inside _ (List.mem_cons_of_mem _ hv))
    simp only [List.count_cons,beq_iff_eq,distr,a,b,List.length_cons]

theorem outside_tree (G : Component W) {ch : Signs G.q} {tr : Signs G.n} (ok : Fitting G ch tr) :
    G.q=1+kappa G := by
  let xs := sources G ch tr
  have all (x : Nat) (mem : x∈xs) : x<G.n+1 := by
    rcases List.mem_append.mp mem with t|r
    · have h := tree_below (parents G) (parents_earlier G) (extended tr) G.n x t;omega
    · obtain ⟨k,_,rfl⟩ := List.mem_map.mp r
      exact Fin.isLt _
  have sum := sum_counts xs (G.n+1) all
  have same : (fun v : Fin (G.n+1)=>xs.count v.val)=(fun v=>perimeter G v-2) := funext ok
  rw [same] at sum
  have aux (vs : List (Fin (G.n+1))) : (vs.map (fun v=>perimeter G v-2)).sum =
      vs.length+(vs.map (fun v=>perimeter G v-3)).sum := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      obtain ⟨k,big,eq⟩ := W.nonElliptic _ (List.getElem_mem (G.face v).isLt)
      have h : perimeter G v=k := by simp [perimeter,half,eq]
      simp [h,ih];omega
  rw [aux,List.length_finRange] at sum
  have len : xs.length=G.n+G.q := by simp [xs,sources,tree_length]
  change _=1+((List.finRange _).map _).sum
  omega

end MuThree.OrdinaryPlanar
