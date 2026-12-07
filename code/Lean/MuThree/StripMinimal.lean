import MuThree.StripCosets

/-! The finite parabolic indexing set of §6D. A right minimum is an actual
permutation of 1,…,3N with increasing entries in each of its three consecutive
N-position blocks. Decode the word from those blocks and prove bijectivity. -/
namespace MuThree.Strip.Minimal
open WebMu.Revised WebMu.Revised.Family WebMu.Revised.Family.Letter

def Minimum (n : Nat) (x : List Nat) :=
  ∃ c b a : List Nat, x=c++b++a ∧ c.length=n ∧ b.length=n ∧ a.length=n ∧
    c.Pairwise (·<·) ∧ b.Pairwise (·<·) ∧ a.Pairwise (·<·) ∧ x.Perm (List.range' 1 (3*n))

private theorem balanced_length (n : Nat) (w : Family.Word) (h : Balanced w n) : w.length=3*n := by
  have ht := total_counts w; rw [h,h,h] at ht; omega

theorem minimum_of_balanced (n : Nat) (w : Family.Word) (h : Balanced w n) : Minimum n (permutation w) := by
  refine ⟨positionsFrom 1 C w,positionsFrom 1 B w,positionsFrom 1 A w,rfl,?_,?_,?_,
    positions_sorted _ _ _,positions_sorted _ _ _,positions_sorted _ _ _,?_⟩
  · rw [length_positions,h]
  · rw [length_positions,h]
  · rw [length_positions,h]
  · simpa [balanced_length n w h] using permutation_perm_range w

private theorem sorted_equal (l m : List Nat) (hl : l.Pairwise (·<·)) (hm : m.Pairwise (·<·))
    (mem : ∀ j, j∈l ↔ j∈m) : l=m := by
  induction l generalizing m with
  | nil => cases m with
    | nil => rfl
    | cons b m => have h := mem b; simp at h
  | cons a l ih => cases m with
    | nil => have h := mem a; simp at h
    | cons b m =>
      obtain ⟨lessA,tailA⟩ := List.pairwise_cons.mp hl
      obtain ⟨lessB,tailB⟩ := List.pairwise_cons.mp hm
      have aMem := (mem a).mp (by simp)
      have bMem := (mem b).mpr (by simp)
      have e : a=b := by
        by_cases eq : a=b
        · exact eq
        · have la := lessA b ((List.mem_cons.mp bMem).resolve_left (Ne.symm eq))
          have lb := lessB a ((List.mem_cons.mp aMem).resolve_left eq); omega
      subst b
      congr 1; apply ih m tailA tailB
      intro j
      by_cases e : j=a
      · subst j; exact ⟨fun h => False.elim (by have := lessA _ h; omega),
                         fun h => False.elim (by have := lessB _ h; omega)⟩
      · simpa [e] using mem j

def pick (c b : List Nat) (j : Nat) : Letter := if j∈c then C else if j∈b then B else A
def fromBlocks (c b : List Nat) (n : Nat) := (List.range' 1 (3*n)).map (pick c b)

private theorem position_filter (i k : Nat) (f : Nat→Letter) (a : Letter) :
    positionsFrom i a ((List.range' i k).map f) = (List.range' i k).filter (fun j => decide (f j = a)) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [List.range'_succ]; simp only [List.map_cons,positionsFrom,List.filter_cons]
    by_cases h : f i=a <;> simp [h,ih]

theorem encoded_blocks (n : Nat) (c b a : List Nat)
    (monoC : c.Pairwise (·<·)) (monoB : b.Pairwise (·<·)) (monoA : a.Pairwise (·<·))
    (perm : (c++b++a).Perm (List.range' 1 (3*n))) :
    let w := fromBlocks c b n
    positionsFrom 1 C w=c ∧ positionsFrom 1 B w=b ∧ positionsFrom 1 A w=a := by
  have nd := perm.nodup_iff.mpr (List.nodup_range')
  have notOther : ∀ j, (j∈b → j∉c) ∧ (j∈a → j∉c ∧ j∉b) := by
    intro j
    rw [List.nodup_append,List.nodup_append] at nd
    exact ⟨fun hb hc => nd.1.2.2 _ hc _ hb rfl,
      fun ha => ⟨fun hc => nd.2.2 _ (by simp [hc]) _ ha rfl,
                  fun hb => nd.2.2 _ (by simp [hb]) _ ha rfl⟩⟩
  have allMem (j : Nat) : j∈List.range' 1 (3*n) ↔ j∈c ∨ j∈b ∨ j∈a := by
    simpa [or_assoc] using (perm.mem_iff (a:=j)).symm
  have go (l : List Nat) (t : Letter) (mono : l.Pairwise (·<·))
      (claim : ∀ j, (j∈c ∨ j∈b ∨ j∈a) ∧ pick c b j=t ↔ j∈l) :
      positionsFrom 1 t (fromBlocks c b n)=l := by
    apply sorted_equal _ _ (positions_sorted _ _ _) mono
    intro j; unfold fromBlocks; rw [position_filter,List.mem_filter,allMem]
    simpa using claim j
  constructor
  · apply go _ _ monoC; intro j; by_cases hc : j∈c <;> by_cases hb : j∈b <;> simp [pick,hc,hb]
  constructor
  · apply go _ _ monoB; intro j; by_cases hb : j∈b
    · simp [pick,hb,(notOther j).1 hb]
    · by_cases hc : j∈c <;> simp [pick,hb,hc]
  · apply go _ _ monoA; intro j; by_cases ha : j∈a
    · have h := (notOther j).2 ha; simp [pick,ha,h.1,h.2]
    · by_cases hb : j∈b <;> by_cases hc : j∈c <;> simp [pick,ha,hb,hc]

theorem exists_balanced (n : Nat) (x : List Nat) (minimal : Minimum n x) :
    ∃ w : Family.Word, Balanced w n ∧ permutation w=x := by
  obtain ⟨c,b,a,rfl,lc,lb,la,mc,mb,ma,p⟩ := minimal
  obtain ⟨Cpos,Bpos,Apos⟩ := encoded_blocks n c b a mc mb ma p
  refine ⟨fromBlocks c b n,?_,?_⟩
  · intro t; rw [←length_positions 1 t]; cases t <;> simp [Cpos,Bpos,Apos,lc,lb,la]
  · simp [permutation,Cpos,Bpos,Apos]

private theorem at_position (w : Family.Word) (i j : Nat) (t : Letter) (hj : j<w.length) :
    i+j∈positionsFrom i t w ↔ w[j]=t := by
  induction w generalizing i j with
  | nil => simp at hj
  | cons a w ih => cases j with
    | zero =>
      have hn : i∉positionsFrom (i+1) t w :=
        fun hm => by have := positions_lower_bound (i+1) t w i hm; omega
      by_cases h : a=t <;> simp [positionsFrom,h,hn]
    | succ j =>
      have ht : j<w.length := by simpa using hj
      have he : i+(j+1)=(i+1)+j := by omega
      by_cases h : a=t <;> simp [positionsFrom,h,he,show i+1+j≠i by omega,ih _ _ ht]

theorem balanced_injective (n : Nat) (w v : Family.Word) (hw : Balanced w n) (hv : Balanced v n)
    (eq : permutation w=permutation v) : w=v := by
  have cuts (z : Family.Word) (hz : Balanced z n) :
      (permutation z).take n=positionsFrom 1 C z ∧
      ((permutation z).drop n).take n=positionsFrom 1 B z ∧
      ((permutation z).drop n).drop n=positionsFrom 1 A z := by
    have c : (positionsFrom 1 C z).length=n := by rw [length_positions,hz]
    have b : (positionsFrom 1 B z).length=n := by rw [length_positions,hz]
    simp only [permutation,List.append_assoc,List.take_left' c,List.drop_left' c,List.take_left' b,List.drop_left' b,
      true_and]
  have L := cuts w hw; have R := cuts v hv
  rw [eq] at L
  have same (t : Letter) : positionsFrom 1 t w = positionsFrom 1 t v := by
    cases t with
    | A => exact L.2.2.symm.trans R.2.2
    | B => exact L.2.1.symm.trans R.2.1
    | C => exact L.1.symm.trans R.1
  apply List.ext_getElem (by rw [balanced_length n w hw,balanced_length n v hv])
  intro j h₁ h₂
  have hx := (at_position w 1 j w[j] h₁).mpr rfl
  rw [same] at hx
  exact ((at_position v 1 j w[j] h₂).mp hx).symm

theorem balanced_bijection (n : Nat) (x : List Nat) :
    Minimum n x ↔ ∃ w : Family.Word, (Balanced w n ∧ permutation w=x) ∧
      ∀ v, Balanced v n → permutation v=x → v=w := by
  constructor
  · intro h
    obtain ⟨w,hw,he⟩ := exists_balanced n x h
    exact ⟨w,⟨hw,he⟩,fun v hv ev => balanced_injective n v w hv hw (ev.trans he.symm)⟩
  · rintro ⟨w,⟨hw,rfl⟩,_⟩; exact minimum_of_balanced n w hw

end MuThree.Strip.Minimal
