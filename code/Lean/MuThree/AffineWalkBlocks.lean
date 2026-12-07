import MuThree.AffineWalkBounds

namespace MuThree.Affine.Walks

/-! A spectral-free lower bound on the central path powers. Select two
length-h binary words with the same number of up-steps. Walking out along
one and backwards along the other gives a closed length-2h walk in [-h,h].
Concatenating blocks loses at most a logarithmic number of bits per block. -/
def bitStrings : Nat → List (List Bool)
  | 0 => [[]]
  | k+1 => (bitStrings k).map (true::·) ++ (bitStrings k).map (false::·)

private theorem strings_size (n : Nat) : (bitStrings n).length=2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bitStrings,ih,Nat.pow_succ]; omega

private theorem bit_length {n : Nat} {p : List Bool} (mem : p∈bitStrings n) : p.length=n := by
  induction n generalizing p with
  | zero => simp [bitStrings] at mem; simp [mem]
  | succ n ih =>
    rcases List.mem_append.mp mem with a|a <;> obtain ⟨x,h,rfl⟩ := List.mem_map.mp a <;> simp [ih h]

private theorem strings_nodup (n : Nat) : (bitStrings n).Nodup := by
  induction n with
  | zero => simp [bitStrings]
  | succ n ih =>
    apply List.nodup_append.mpr
    refine ⟨List.pairwise_map.mpr (ih.imp (fun ne he => ne (List.cons.inj he).2)),
      List.pairwise_map.mpr (ih.imp (fun ne he => ne (List.cons.inj he).2)),?_⟩
    intro p hp q hq eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hq
    simp at eq

def net : List Bool → Int
  | [] => 0
  | b::bs => delta b + net bs

private theorem net_height (xs : List Bool) (k : Nat) : height xs k = net (xs.take k) := by
  induction xs generalizing k with
  | nil => simp [height,net]
  | cons b xs ih => cases k <;> simp [height,net,ih]

private theorem net_append (xs ys : List Bool) : net (xs++ys)=net xs+net ys := by
  induction xs with
  | nil => simp [net]
  | cons b bs ih => simp [net,ih]; omega

private theorem net_range (xs : List Bool) : -(xs.length:Int) ≤ net xs ∧ net xs ≤ xs.length := by
  induction xs with
  | nil => simp [net]
  | cons b xs ih => cases b <;> simp [net,delta] <;> omega

private theorem net_ones (xs : List Bool) : net xs = 2 * ((xs.count true : Nat):Int) - xs.length := by
  induction xs with
  | nil => simp [net]
  | cons b xs ih => cases b <;> simp [net,delta,ih] <;> omega

private def mirror (xs : List Bool) := xs.reverse.map Bool.not

private theorem mirror_mirror (xs : List Bool) : mirror (mirror xs)=xs := by
  simp [mirror,List.map_reverse,List.map_map,Function.comp_def]

private theorem net_mirror (xs : List Bool) : net (mirror xs) = -net xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have eq : mirror (b::xs) = mirror xs ++ [!b] := by simp [mirror]
    rw [eq,net_append,ih]
    cases b <;> simp [net,delta] <;> omega

private theorem complete_path {h n : Nat} (a b : Int) {xs : List Bool} (len : xs.length=n)
    (endAt : a+height xs n=b) (all : ∀ k≤n, -(h:Int)≤a+height xs k ∧ a+height xs k≤h) :
    xs ∈ paths h a b n := by
  induction xs generalizing n a with
  | nil =>
    have eq : n=0 := by simpa using len.symm
    subst n
    have := all 0 (by omega)
    simp [height] at endAt this
    simp [paths,endAt] at *
    omega
  | cons up xs ih =>
    cases n with
    | zero => simp at len
    | succ n =>
      have prev : xs.length=n := by simpa using len
      have start := all 0 (by omega)
      simp only [height,Int.add_zero] at start
      rw [paths,if_pos start]
      have tail : xs ∈ paths h (a+delta up) b n := by
        apply ih _ prev
        · simp only [height] at endAt; omega
        · intro k hk
          have := all (k+1) (by omega)
          simp only [height] at this; omega
      cases up
      · apply List.mem_append.mpr
        exact Or.inr (List.mem_map.mpr ⟨xs,by simpa [delta,Int.sub_eq_add_neg] using tail,rfl⟩)
      · apply List.mem_append.mpr
        exact Or.inl (List.mem_map.mpr ⟨xs,by simpa [delta] using tail,rfl⟩)

private theorem block_ok {h : Nat} {p q : List Bool} (hp : p.length=h) (hq : q.length=h)
    (same : p.count true=q.count true) : p ++ mirror q ∈ paths h 0 0 (2*h) := by
  let xs := p ++ mirror q
  have len : xs.length=2*h := by simp [xs,mirror,hp,hq]; omega
  have closed : net xs=0 := by
    change net (p++mirror q)=0
    rw [net_append,net_mirror,net_ones,net_ones,hp,hq,same]
    omega
  apply complete_path 0 0 len
  · simp [net_height,←len,closed]
  · intro k hk
    have before := net_range (xs.take k)
    have after := net_range (xs.drop k)
    have sum := net_append (xs.take k) (xs.drop k)
    simp [closed] at sum
    simp [len] at before after
    simp only [Int.zero_add,net_height]
    by_cases small : k≤h <;> omega

private def buckets (h j : Nat) := (bitStrings h).filter fun w => w.count true=j

private theorem many_words (h : Nat) : ∃ j≤h, 2^h≤(h+1)*(buckets h j).length := by
  obtain ⟨j,hj,top⟩ := maximum_to (fun k => (buckets h k).length) h
  have inc (p : List Bool) (hp : p∈bitStrings h) : p∈(List.range (h+1)).flatMap (buckets h) := by
    have cnt := List.count_le_length (a:=true) (l:=p)
    have lk := bit_length hp
    exact List.mem_flatMap.mpr ⟨p.count true,List.mem_range.mpr (by omega),by simp [buckets,hp]⟩
  have a := nodup_subset_length (strings_nodup h) inc
  have b := flat_length (List.range (h+1)) (buckets h) _ (fun k hk => top k (by have := List.mem_range.mp hk;omega))
  simpa [strings_size] using (show ∃ j≤h, (bitStrings h).length≤(h+1)*(buckets h j).length from
    ⟨j,hj,Nat.le_trans a (by simpa using b)⟩)

private theorem bucket_power (h j : Nat) : (buckets h j).length^2≤pathPower h 0 0 (2*h) := by
  let B := buckets h j
  let all := B.flatMap fun p => B.map fun q => p ++ mirror q
  have member {p : List Bool} (hp : p∈B) : p.length=h ∧ p.count true=j := by
    obtain ⟨a,b⟩ := List.mem_filter.mp hp
    exact ⟨bit_length a,by simpa using b⟩
  have nd : B.Nodup := List.filter_sublist.nodup (strings_nodup h)
  have nodup : all.Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨?_,?_⟩
    · intro p _
      apply List.pairwise_map.mpr
      apply nd.imp
      intro q r ne eq
      have tail := List.append_cancel_left eq
      have := congrArg mirror tail
      exact ne (by simpa [mirror_mirror] using this)
    · have lenPairs : B.Pairwise (fun p r => p.length=h ∧ r.length=h ∧ p≠r) := by
        apply List.pairwise_iff_forall_sublist.mpr
        intro p r sub
        have pm := member (sub.subset (by simp : p∈[p,r]))
        have rm := member (sub.subset (by simp : r∈[p,r]))
        exact ⟨pm.1,rm.1,(List.pairwise_iff_forall_sublist.mp nd) sub⟩
      apply lenPairs.imp
      intro p r data x hx y hy eq
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp hy
      have take := congrArg (List.take h) eq
      apply data.2.2
      simpa [List.take_append,data.1,data.2.1] using take
  have inc (p : List Bool) (hp : p∈all) : p∈paths h 0 0 (2*h) := by
    obtain ⟨x,hx,hm⟩ := List.mem_flatMap.mp hp
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
    exact block_ok (member hx).1 (member hy).1 ((member hx).2.trans (member hy).2.symm)
  have size_aux (l : List (List Bool)) : (l.flatMap fun p => B.map fun q => p++mirror q).length=l.length*B.length := by
    induction l with
    | nil => simp
    | cons p ps ih =>
      simp only [List.flatMap_cons,List.length_cons,List.length_append,List.length_map,ih,Nat.add_mul,Nat.one_mul]
      omega
  have s := nodup_subset_length nodup inc
  rw [paths_length] at s
  simpa [all,size_aux,Nat.pow_succ] using s

/-- Every 2h-step block has at least 4^h/(h+1)^2 closed walks, with
no eigenvalue or trigonometric input. -/
theorem block_mass (h : Nat) : (2^h)^2 ≤ (h+1)^2 * pathPower h 0 0 (2*h) := by
  obtain ⟨j,_,words⟩ := many_words h
  have lift := Nat.pow_le_pow_left words 2
  rw [Nat.mul_pow] at lift
  exact Nat.le_trans lift (Nat.mul_le_mul_left _ (bucket_power h j))

/-- Gluing at a given intermediate site injects closed path blocks into
walks of the combined length. -/
theorem join_power (h p q : Nat) (a b c : Int) :
    pathPower h a b p * pathPower h b c q ≤ pathPower h a c (p+q) := by
  induction p generalizing a with
  | zero =>
    simp only [Nat.zero_add,pathPower]
    split <;> simp_all
  | succ p ih =>
    rw [show (p+1)+q=(p+q)+1 by omega]
    simp only [pathPower]
    split <;> rename_i range
    · have u := ih (a+1)
      have d := ih (a-1)
      simp only [Nat.add_mul]
      omega
    · simp

end MuThree.Affine.Walks
