import WebMu.Revised.KLReferences

/-! The two lower words and the upper word of Theorem 1E.2. The permutation
is the companion's ordered list of C, then B, then A positions. -/
namespace MuThree.Strip.Words
open WebMu.Revised WebMu.Revised.Family WebMu.Revised.Family.Letter
abbrev Word := WebMu.Revised.Family.Word

def S : Word := [A,A,B,A,B,B,A,A,C,A,C,C]
def end₂ : Word := [A,A,B,B,C,C]
def end₁ : Word := ABC ++ ABC
def half (k : Nat) := 6 + 3*k
def upperPrefix (k : Nat) := S ++ wordPower U k
def lowerPrefix (k : Nat) := wordPower ABC (4+3*k)
def upper (k : Nat) := upperPrefix k ++ V₀
def lower (second : Bool) (k : Nat) := lowerPrefix k ++ (if second then end₂ else end₁)

theorem content_upper (k : Nat) : Balanced (upper k) (half k) := by
  intro x
  cases x <;> simp [upper, upperPrefix,count_append,count_repeat,S,U,V₀,count,half] <;> omega

theorem content_lower (s : Bool) (k : Nat) : Balanced (lower s k) (half k) := by
  intro x
  cases s <;> cases x <;>
    simp [lower,lowerPrefix,count_append,count_repeat,ABC,count,half,end₁,end₂] <;> omega

theorem dominant_upper (k : Nat) : Dominant (upper k) := by
  have hS : Safe (0,0) S := by decide
  have rS : run (0,0) S = (3,0) := by decide
  have hU := repeat_cycle (3,0) U (by decide) (by decide) k
  have hV : Safe (3,0) V₀ := by decide
  unfold Dominant upper upperPrefix
  rw [safe_append, safe_append, run_append, rS, hU.2]
  exact ⟨⟨hS, hU.1⟩, hV⟩

theorem prefix_lengths (k : Nat) :
    (upperPrefix k).length = 12+9*k ∧ (lowerPrefix k).length = 12+9*k := by
  simp [upperPrefix,lowerPrefix,S,U,ABC,length_repeat, Nat.mul_comm]; omega

theorem periodic_lower (k : Nat) : lower false k = wordPower ABC (half k) := by
  change wordPower ABC (4+3*k) ++ wordPower ABC 2 = _
  rw [←wordPower_add]
  congr 1; unfold half; omega

theorem tail_prefix_order (u : Nat) :
    count A (end₂.take u) ≤ count A (V₀.take u) + 2 ∧
    count C (V₀.take u) ≤ count C (end₂.take u) + 1 := by
  by_cases hu : 6 ≤ u
  · rw [List.take_of_length_le (show end₂.length ≤ u by exact hu),
      List.take_of_length_le (show V₀.length ≤ u by exact hu)]
    decide
  · have hs : u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 := by omega
    rcases hs with h|h|h|h|h|h <;> subst u <;> decide

theorem prefix_order (s : Bool) (k t : Nat) :
    count A ((lower s k).take t) ≤ count A ((upper k).take t) ∧
    count C ((upper k).take t) ≤ count C ((lower s k).take t) := by
  have alt := alternating_prefix_extrema _ (half k) t (dominant_upper k) (content_upper k)
  rw [← periodic_lower] at alt
  cases s with
  | false => exact alt
  | true =>
    by_cases h : t ≤ (lowerPrefix k).length
    · have he : (lower true k).take t = (lower false k).take t := by
        simp [lower,List.take_append,h]
      rwa [he]
    · have len := prefix_lengths k
      have upperLen : (upperPrefix k).length = (lowerPrefix k).length := len.1.trans len.2.symm
      have hi : (lowerPrefix k).length ≤ t := by omega
      have hu : (upperPrefix k).length ≤ t := by omega
      have tail := tail_prefix_order (t-(lowerPrefix k).length)
      simp only [upper, lower, List.take_append, List.take_of_length_le hu,
        List.take_of_length_le hi,upperLen,count_append,if_true] at *
      simp [upperPrefix,lowerPrefix, S,U,ABC,count_repeat, count] at *
      omega

theorem perm_order (s : Bool) (k : Nat) :
    RankLe (permutation (lower s k)) (permutation (upper k)) := by
  constructor
  · have hl := total_counts (lower s k)
    have hu := total_counts (upper k)
    have cl : ∀ z, count z (lower s k) = half k := content_lower s k
    have cu : ∀ z, count z (upper k) = half k := content_upper k
    simp only [cl,cu] at hl hu
    have p₁ := List.Perm.length_eq (permutation_perm_range (lower s k))
    have p₂ := List.Perm.length_eq (permutation_perm_range (upper k))
    simp at p₁ p₂; omega
  · intro j t
    exact rankCount_monotone _ _ (half k) _ _ (content_lower s k) (content_upper k)
      (prefix_order s k t).1 (prefix_order s k t).2

theorem inv_upper (k : Nat) :
    inversions (upper k) = inversions (wordPower U k) + 36*k + 21 := by
  simp [upper, upperPrefix, inversions_append, cross, count_append, count_repeat,
    S,U,V₀,inversions,smaller,count]; omega

theorem lower_tail_drop (k : Nat) :
    inversions (lower true k) + 3 = inversions (lower false k) := by
  simp [lower,inversions_append,cross,end₁,end₂,ABC,count,smaller,inversions]
  omega

theorem length_gap (s : Bool) (k : Nat) :
    coxeterLength (permutation (upper k)) =
      coxeterLength (permutation (lower s k)) + 17*k + (if s then 21 else 24) := by
  have cu : ∀ z, count z (upper k) = half k := content_upper k
  have cl : ∀ z, count z (lower s k) = half k := content_lower s k
  have h₁ := ascending_inversions (upper k)
  have h₂ := ascending_inversions (lower s k)
  simp only [cu,cl] at h₁ h₂
  have up := permutation_coxeterLength 1 (upper k)
  have lo := permutation_coxeterLength 1 (lower s k)
  change coxeterLength (permutation (upper k)) = _ at up
  change coxeterLength (permutation (lower s k)) = _ at lo
  rw [up, lo]
  have iu := inv_U_doubled k
  have ic := inv_upper k
  have ia := inv_ABC_doubled (half k)
  rw [← periodic_lower] at ia
  have it := lower_tail_drop k
  have quad : 3*half k*half k = 108 + 108*k + 27*(k*k) := by unfold half; grind
  rw [quad] at ia
  rw [Nat.mul_assoc] at iu
  unfold half at ia
  cases s <;> simp only [Bool.false_eq_true, if_false, if_true] at * <;> omega

end MuThree.Strip.Words
