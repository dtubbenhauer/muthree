import MuThree.AnnularReading
/-! The row arithmetic of Appendix B agrees with taking a prefix of an
actual sorted list of period labels. Comparing cumulative counts at every
threshold determines all label multiplicities. -/
namespace MuThree.Annular

theorem tally_mass (xs : List Int) : (tally xs).mass=xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [tally,plus,block,ih,List.length_cons]; omega

theorem tally_below (xs : List Int) (j : Int) :
    (tally xs).below j=(xs.filter (fun a=>decide (a≤j))).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a≤j <;> simp [tally,plus,block,h,ih,Nat.add_comm]

private theorem no_lower (xs : List Int) {j : Int} (none : ∀x∈xs, j<x) :
    (tally xs).below j=0 := by
  rw [tally_below]
  simp only [List.length_eq_zero_iff]
  apply List.filter_eq_nil_iff.mpr; intro x hx; simpa using (show ¬x≤j by have := none x hx;omega)

private theorem all_lower (xs : List Int) {j : Int} (all : ∀x∈xs,x≤j) :
    (tally xs).below j=xs.length := by
  rw [tally_below,List.filter_eq_self.mpr (by intro x hx; simp [all x hx])]

theorem smallest (xs : List Int) (sorted : xs.Pairwise (·≤·)) (k : Nat) (j : Int) :
    (tally (xs.take k)).below j=taken true (tally xs) (min k xs.length) j := by
  induction xs generalizing k with
  | nil => simp [tally,taken,vacant]
  | cons a xs ih =>
    obtain ⟨ordered,tail⟩ := List.pairwise_cons.mp sorted
    cases k with
    | zero => simp [tally,taken,vacant]
    | succ k =>
      have rest := ih tail k
      by_cases before : a≤j
      · simp only [List.take_succ_cons,tally,plus,block,if_pos before,List.length_cons,taken,
          Bool.true_eq,↓reduceIte] at rest ⊢
        omega
      · have bad : ∀x∈xs,j<x := fun x hx => by have := ordered x hx; omega
        have neither : ∀x∈xs.take k,j<x := fun x hx => bad x (List.mem_of_mem_take hx)
        simp [tally,taken,plus,block,before,no_lower xs bad,no_lower (xs.take k) neither]

theorem largest (xs : List Int) (sorted : xs.Pairwise (·≥·)) (k : Nat) (j : Int) :
    (tally (xs.take k)).below j=taken false (tally xs) (min k xs.length) j := by
  induction xs generalizing k with
  | nil => simp [tally,taken,vacant]
  | cons a xs ih =>
    obtain ⟨ordered,tail⟩ := List.pairwise_cons.mp sorted
    cases k with
    | zero =>
      have le : (tally (a::xs)).below j≤(tally (a::xs)).mass := by
        rw [tally_below,tally_mass]; apply List.length_filter_le
      simp only [List.take_zero,tally,taken,vacant,Nat.zero_min,↓reduceIte,Nat.sub_zero]
      exact (Nat.sub_eq_zero_of_le le).symm
    | succ k =>
      have rest := ih tail k
      by_cases after : a≤j
      · have h : ∀x∈xs,x≤j := fun x hx => by have := ordered x hx; omega
        have ht : ∀x∈xs.take k,x≤j := fun x hx => h x (List.mem_of_mem_take hx)
        simp only [List.take_succ_cons,tally,taken,plus,block,if_pos after,Bool.false_eq_true,↓reduceIte,
          all_lower xs h,all_lower (xs.take k) ht,List.length_take,List.length_cons,tally_mass]
        omega
      · simp only [List.take_succ_cons,tally,taken,plus,block,if_neg after,Bool.false_eq_true,↓reduceIte,List.length_cons,
            tally_mass,Nat.zero_add] at rest ⊢
        omega

/-- Recover the inverse-window entries from the *executed* periodic
Schur transfers. Every output period comes from its actual sorted row;
the affine column is the same element used in the cohomology theorem. -/
theorem physical_column (m : Nat) (hm : 2≤m) (j : Fin (2*m+1)) :
    let k := Affine.Weight.residue m j.val
    let i := rowOf m k
    let t := slotOf m k
    ∃ z, backwardSweeps m (m-1) i=tally (finalRow m i) ∧
      (finalRow m i).Pairwise (·≥·) ∧ (finalRow m i)[t]?=some z ∧
      Affine.Windows.entry (Affine.Weight.uWindow m hm) j =
        (k:Int)+1-(2*(m:Int)+1)*z := by
  let k := Affine.Weight.residue m j.val
  have bound : k≤2*m := by
    have h := ((Affine.Weight.sortingPermutation m hm).f j).isLt
    change k<2*m+1 at h; omega
  exact ⟨Affine.Weight.z m k,swept_row m hm _,sorted_row m _ hm,
    literal_winding m k hm bound,Affine.Weight.increasing_window m hm j⟩

end MuThree.Annular
