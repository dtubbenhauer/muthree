import MuThree.StripVariationKL

/-! The full linear-term-to-ordinary-μ comparison also for length gap one,
needed in §6D. A right parabolic permutes values *within each of the three
position blocks*. Sorting those blocks calculates the minimum representative.
This rules out a diagonal correction, including when the gap is exactly one. -/
namespace MuThree.Strip
open WebMu WebMu.Revised WebMu.Revised.Algebra WebMu.Revised.Family WebMu.Laurent
open WebMu.Revised.Family.Letter

def parabolicMinimum (n : Nat) (x : List Nat) :=
  (x.take n).mergeSort ++ ((x.drop n).take n).mergeSort ++ ((x.drop n).drop n).mergeSort

private theorem pos_ge (i : Nat) (a : Letter) (w : Family.Word) (j : Nat)
    (h : j ∈ positionsFrom i a w) : i≤j := by
  induction w generalizing i with
  | nil => simp [positionsFrom] at h
  | cons b w ih =>
    simp only [positionsFrom] at h
    split at h
    · rcases List.mem_cons.mp h with he|hm
      · omega
      · have := ih (i+1) hm; omega
    · have := ih (i+1) h; omega

private theorem pos_sorted (i : Nat) (a : Letter) (w : Family.Word) :
    (positionsFrom i a w).mergeSort = positionsFrom i a w := by
  apply List.mergeSort_of_sorted
  induction w generalizing i with
  | nil => exact .nil
  | cons b w ih =>
    simp only [positionsFrom]; split
    · apply List.pairwise_cons.mpr
      exact ⟨fun j hj => decide_eq_true (by have := pos_ge (i+1) a w j hj; omega),ih _⟩
    · exact ih _

theorem already_minimal (n : Nat) (w : Family.Word) (hw : Balanced w n) :
    parabolicMinimum n (permutation w) = permutation w := by
  have hc : (positionsFrom 1 C w).length=n := by rw [length_positions,hw]
  have hb : (positionsFrom 1 B w).length=n := by rw [length_positions,hw]
  unfold parabolicMinimum permutation
  simp only [List.append_assoc]
  rw [List.take_left' hc,List.drop_left' hc,List.take_left' hb,List.drop_left' hb]
  simp only [pos_sorted,List.append_assoc]

/-- The indexing set in Deodhar's parabolic formula consists of xu with
u in the right parabolic. Consequently sorting the three blocks of each
index returns x. This is independent of the tensor or the chosen family. -/
structure RightParabolicTerms (K : KLReferences) : Prop where
  same_coset : ∀ n (a c : Family.Word), Balanced a n → Balanced c n →
    ∀ t ∈ K.terms n (permutation a) (permutation c), parabolicMinimum n t.1 = permutation a

theorem linear_gap_one (K : KLReferences) (P : RightParabolicTerms K)
    (n : Nat) (a c : Family.Word) (ha : Balanced a n) (hc : Balanced c n)
    (hle : RankLe (permutation a) (permutation c))
    (gap : coxeterLength (permutation c)=coxeterLength (permutation a)+1) :
    ordinaryMu K (permutation a) (permutation c) =
      coeff (substituteKL ((coxeterLength (permutation c):Int)-coxeterLength (permutation a))
        (K.parabolic n (permutation a) (permutation c))) (-1) := by
  have hne : permutation a ≠ permutation c := by
    intro e; rw [e] at gap; omega
  have hzero : ∀ t ∈ K.terms n (permutation a) (permutation c),
      coeff (K.ordinary t.1 (permutation c)) (0:Int)=0 := by
    intro t ht
    apply Classical.byContradiction; intro nz
    have ho := K.ordinary_support t.1 (permutation c) 0 nz
    rcases ho with e | e
    · have h := P.same_coset n a c ha hc t ht
      rw [e.1,already_minimal n c hc] at h
      exact hne h.symm
    · have h1 := K.length_additive n a c ha hc t ht
      have h2 := K.nonidentity n a c ha hc t ht
      omega
  have hp := K.alternating n a c ha hc hle 0
  rw [KLTop.alternatingRest_zero _ _ _ _ hzero,Int.add_zero] at hp
  have hd : coxeterLength (permutation c)-coxeterLength (permutation a)=1 := by omega
  have hdi : (coxeterLength (permutation c):Int) - coxeterLength (permutation a)=1 := by omega
  rw [hdi,substituteKL_coefficient _ 1 0 (by decide)]
  unfold ordinaryMu; simp only [hd]
  simpa [hle,hne,hd] using hp.symm

/-- Uniform comparison for every off-leading comparable balanced word of
smaller length, including length-one gaps. -/
theorem linear_any_strict_gap (K : KLReferences) (P : RightParabolicTerms K)
    (n : Nat) (a c : Family.Word) (ha : Balanced a n) (hc : Balanced c n)
    (hle : RankLe (permutation a) (permutation c))
    (gap : coxeterLength (permutation a)<coxeterLength (permutation c)) :
    ordinaryMu K (permutation a) (permutation c) =
      coeff (substituteKL ((coxeterLength (permutation c):Int)-coxeterLength (permutation a))
        (K.parabolic n (permutation a) (permutation c))) (-1) := by
  by_cases big : coxeterLength (permutation a)+3≤coxeterLength (permutation c)
  · exact ordinary_from_linear K n a c ha hc hle big
  by_cases one : coxeterLength (permutation c)=coxeterLength (permutation a)+1
  · exact linear_gap_one K P n a c ha hc hle one
  have d : coxeterLength (permutation c)-coxeterLength (permutation a)=2 := by omega
  have di : (coxeterLength (permutation c):Int)-coxeterLength (permutation a)=2 := by omega
  rw [di,show (2:Int)=(2:Nat) by rfl,even_substitution _ 2 (by decide)]
  unfold ordinaryMu; simp [d]

end MuThree.Strip
