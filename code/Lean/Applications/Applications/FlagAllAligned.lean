import Applications.FlagOriginal

namespace MuThree.Application.FlagOriginal
open FlagKwon FlagLongest MuThree.FlagLabels WebMu.Revised.RSKBumping

private theorem generic_lower_tableaux (r : ℕ) (b : ℕ→Bool) :
    computation (reversedTriples (cutDimension r b)) =
      ⟨standardized (rawRows false r (signedColumns r b)),standardized (rawRows true r (signedColumns r b))⟩ := by
  by_cases large : 2≤r
  · exact aligned_lower_RSK _ _ large
  rcases (by omega : r=0 ∨ r=1) with rfl|rfl
  · simp [cutDimension,remainderHeight,signedColumns,signedColumn,List.finRange_succ] <;> decide
  · cases h : b 0 <;> simp [cutDimension,remainderHeight,signedColumns,signedColumn,containsLetter,
      List.finRange_succ,List.range'_succ,List.filter_cons,h,width] <;> decide

/-- Any cut between pairs, including either orientation of a pair crossing
the midpoint. For a fixed cut the dimension is the literal difference of
the highest and boundary prefixes, without a subsequent sign reversal. -/
theorem matching_permutation {r D : ℕ} (R : Schensted) (T : Rectangle r 3) (G : Orbit T D)
    (signs : ℕ→Bool) (dimension : D=cutDimension r signs) (flow : T.cols=signedColumns r signs) :
    G.w=Layered.triples D := by
  apply R.inverse
  have native := (arrays _ G R).1
  rw [flow] at native
  have line : word (Layered.triples D)=reversedTriples D := by
    simpa [word,List.ofFn_eq_map] using Layered.oneLine_triples D
  exact native.trans ((show _=computation (reversedTriples D) by
    simpa only [dimension] using (generic_lower_tableaux r signs).symm).trans (congrArg computation line.symm))

end MuThree.Application.FlagOriginal
