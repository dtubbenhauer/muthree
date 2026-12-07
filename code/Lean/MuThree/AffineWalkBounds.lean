import MuThree.AffineWalkFamily
import MuThree.AffineWindows

namespace MuThree.Affine.Walks

theorem maximum_to (f : Nat→Nat) (n : Nat) :
    ∃ j≤n, ∀ k≤n, f k≤f j := by
  induction n with
  | zero =>
    refine ⟨0,by omega,?_⟩
    intro k hk
    have e : k=0 := by omega
    simp [e]
  | succ n ih =>
    obtain ⟨j,hj,max⟩ := ih
    by_cases bigger : f j≤f (n+1)
    · refine ⟨n+1,by omega,?_⟩
      intro k hk
      by_cases last : k=n+1
      · simp [last]
      · exact Nat.le_trans (max k (by omega)) bigger
    · refine ⟨j,by omega,?_⟩
      intro k hk
      by_cases last : k=n+1
      · rw [last]; omega
      · exact max k (by omega)

theorem flat_length (xs : List Nat) (choices : Nat → List α) (B : Nat)
    (h : ∀ i ∈ xs, (choices i).length≤B) : (xs.flatMap choices).length ≤ xs.length*B := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have a := h i (by simp)
    have b := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- Pigeonhole for an explicitly verified family of distinct semistandard
tableaux with uniformly bounded charge. -/
theorem charge_pigeonhole (m : Nat) (kostka : Nat→Nat) (nr : NR_charge_formula m kostka)
    (family : List (Cell m→Nat)) (nd : family.Nodup) (B : Nat)
    (cert : ∀ T ∈ family, ∃ j≤B, InChargeClass m T j) :
    ∃ j≤B, family.length≤(B+1)*kostka j := by
  let ts := fun j => Classical.choose (nr j)
  have valid (j : Nat) := Classical.choose_spec (nr j)
  obtain ⟨j,hj,top⟩ := maximum_to kostka B
  have inside (T : Cell m→Nat) (hT : T∈family) : T∈(List.range (B+1)).flatMap ts := by
    obtain ⟨k,cut,hk⟩ := cert T hT
    exact List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (by omega),((valid k).2.1 T).mpr hk⟩
  have combined := nodup_subset_length nd inside
  have hs := flat_length (List.range (B+1)) ts (kostka j) (by
    intro k hk
    have n := (valid k).2.2
    have upper := top k (by have := List.mem_range.mp hk; omega)
    dsimp [ts]; omega)
  simp only [List.length_range] at hs
  exact ⟨j,hj,Nat.le_trans combined hs⟩

/-- Finite-rank bounded-walk inequality underlying the second estimate
of Theorem 1E.3. Its numerator is exactly the product of the central
entries of the path adjacency powers, one for each independently chosen
row. All scan, injection, and pigeonhole steps are internal proofs. -/
theorem bounded_walk_coefficient (m h : Nat) (hm : 2≤m) (hh : 1≤h) (D : Windows.KLWindows m)
    (kostka : Nat→Nat) (nr : NR_charge_formula m kostka) (spherical : Windows.NR_spherical D kostka)
    (c : Windows.Window (2*m+1)) (hc : Windows.inCoset m c)
    (rightMax : ∀ g, Windows.Bruhat (Windows.right c g) c) :
    ∃ d : Int, 1≤d ∧ d≤((2*h+1)*(m*(2*m+1)):Nat) ∧ familySize h (m-1) ≤
      (h*(m*(2*m+1))+1)*Windows.factorial (2*m+1)*
        Windows.normalizeCoeff (D.polynomial D.longest c) ((D.coxLength c:Int)-D.coxLength D.longest) d := by
  obtain ⟨num,nd,witness⟩ := walk_fillings_cert m h hm hh
  obtain ⟨j,low,mass⟩ := charge_pigeonhole m kostka nr _ nd _ witness
  rw [num] at mass
  have pos := size_pos h (m-1) hh
  have jpos : 0<kostka j := by
    by_cases z : kostka j=0
    · rw [z,Nat.mul_zero] at mass; omega
    · omega
  obtain ⟨d,lower,upper,kl⟩ := Windows.spherical_to_ordinary m hm D kostka spherical c hc rightMax j jpos
  refine ⟨d,lower,?_,?_⟩
  · have le : (j:Int) ≤ (↑(h*(m*(2*m+1))):Int) := by omega
    have algebra : ((↑((2*h+1)*(m*(2*m+1))):Int)) =
        2*(↑(h*(m*(2*m+1))):Int)+(↑(m*(2*m+1)):Int) := by simp; grind
    omega
  · rw [Nat.mul_assoc]
    exact Nat.le_trans mass (Nat.mul_le_mul_left _ kl)

end MuThree.Affine.Walks
