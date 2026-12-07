import MuThree.StripVariation

/-! From §6C's weighted paths to ordinary KL coefficients. Triangularity
is needed because individual lower words can be incomparable with the upper
one. The extra literature input is stated for all balanced words. -/
namespace MuThree.Strip.Variation
open WebMu WebMu.Laurent WebMu.Revised WebMu.Revised.Algebra WebMu.Revised.Bar
open WebMu.Revised.Family WebMu.Revised.WebCanonical

structure TriangularFKK (R : BarReferences) (A : AtomicCoordinates R)
    (W : WebCanonical.References R A.toCoordinateReferences) : Prop where
  incomparable : ∀ n (s : Signs), s = positive (3*n) →
    ∀ (a c : Family.Word) (aw cw : TensorWord s),
      aw.val = encodeLetters a → cw.val = encodeLetters c →
      Balanced a n → Balanced c n → Dominant c →
      ¬ RankLe (permutation a) (permutation c) → (W.characterization s).canonical cw aw = 0

def initial : Family.Word := wordPower ABC 4
def segmentWord (es : List WebMu.Word) (v : WebMu.Word) : Family.Word :=
  match es with
  | [] => v.map decodeLetter
  | e::es => e.map decodeLetter ++ segmentWord es v

def lowerWord (es : List WebMu.Word) (v : WebMu.Word) : Family.Word := initial ++ segmentWord es v

theorem length_content (w : WebMu.Word) (k : Nat) (hw : w ∈ decorations (3*k)) :
    Balanced (w.map decodeLetter) k := by
  obtain ⟨len,_,_,hab,hbc⟩ := (decorations_exact w _).mp hw
  have size := total_counts (w.map decodeLetter)
  simp only [List.length_map,len] at size
  intro x; cases x <;> omega

theorem segment_content (es : List WebMu.Word) (v : WebMu.Word)
    (he : ∀ e ∈ es, e ∈ decorations 9) (hv : v ∈ decorations 6) :
    Balanced (segmentWord es v) (2+3*es.length) := by
  induction es with
  | nil => exact length_content v 2 hv
  | cons e es ih =>
    have h := length_content e 3 (he e (by simp))
    have ht := ih (fun w hw => he w (by simp [hw]))
    intro x
    rw [segmentWord,count_append,h x,ht x,List.length_cons]
    omega

theorem lower_content (es : List WebMu.Word) (v : WebMu.Word)
    (he : ∀ e ∈ es, e ∈ decorations 9) (hv : v ∈ decorations 6) :
    Balanced (lowerWord es v) (Words.half es.length) := by
  have h : ∀ x, count x (segmentWord es v)=2+3*es.length := segment_content es v he hv
  intro x
  cases x <;> simp [lowerWord,count_append,initial,count_repeat,ABC,count,h,Words.half] <;> omega

/-- Changing k balanced middle words and one tail can remove at most 9k+3
inversions from the all-alternating lower word. Cross-block inversions depend
only on the three contents. -/
theorem segment_inv_bound (es : List WebMu.Word) (v : WebMu.Word)
    (he : ∀ e ∈ es, e ∈ decorations 9) (hv : v ∈ decorations 6) :
    inversions (wordPower ABC (2+3*es.length)) ≤ inversions (segmentWord es v) + 9*es.length+3 := by
  induction es with
  | nil =>
    change 3 ≤ _ + 9*0 + 3
    omega
  | cons e es ih =>
    have hh : ∀ x, count x (e.map decodeLetter)=3 := length_content e 3 (he e (by simp))
    have ht : ∀ e ∈ es, e ∈ decorations 9 := fun w hw => he w (by simp [hw])
    have h := ih ht
    have hc : ∀ x, count x (segmentWord es v)=2+3*es.length := segment_content _ _ ht hv
    rw [List.length_cons,show 2+3*(es.length+1)=3+(2+3*es.length) by omega,wordPower_add,segmentWord,
      inversions_append,inversions_append]
    have nine : inversions (wordPower ABC 3)=9 := by decide
    have same : cross (wordPower ABC 3) (wordPower ABC (2+3*es.length)) =
        cross (e.map decodeLetter) (segmentWord es v) := by simp [cross,hh,hc,count_repeat,ABC,count]
    rw [nine,same]; omega

theorem variation_gap (es : List WebMu.Word) (v : WebMu.Word)
    (he : ∀ e ∈ es,e ∈ decorations 9) (hv : v ∈ decorations 6) :
    coxeterLength (permutation (lowerWord es v))+3 ≤
      coxeterLength (permutation (Words.upper es.length)) := by
  let k := es.length
  have hseg := segment_inv_bound es v he hv
  have segC : ∀ x, count x (segmentWord es v)=2+3*es.length := segment_content _ _ he hv
  have ref := Words.length_gap false k
  have lowerC : ∀ x, count x (lowerWord es v)=Words.half es.length := lower_content es v he hv
  have refC : ∀ x, count x (Words.lower false k)=Words.half es.length := Words.content_lower false k
  have h₁ := ascending_inversions (lowerWord es v)
  have h₂ := ascending_inversions (Words.lower false k)
  simp only [lowerC,refC] at h₁ h₂
  have hl := permutation_coxeterLength 1 (lowerWord es v)
  have hr := permutation_coxeterLength 1 (Words.lower false k)
  change coxeterLength (permutation (lowerWord es v)) = _ at hl
  change coxeterLength (permutation (Words.lower false k)) = _ at hr
  have word : Words.lower false k = initial ++ wordPower ABC (2+3*es.length) := by
    rw [Words.periodic_lower,initial,←wordPower_add]; unfold Words.half k; congr 1; omega
  have same : cross initial (wordPower ABC (2+3*es.length)) = cross initial (segmentWord es v) := by
    simp [cross,count_repeat,segC,ABC,count]
  have bound : inversions (Words.lower false k) ≤ inversions (lowerWord es v)+9*k+3 := by
    rw [word,lowerWord,inversions_append,inversions_append,same]; dsimp [k]; omega
  simp at ref
  change coxeterLength (permutation (lowerWord es v))+3 ≤ coxeterLength (permutation (Words.upper k))
  omega

theorem valid_of_mem_decorations {w : WebMu.Word} {n : Nat} (h : w ∈ decorations n) : validWord n w = true :=
  (Bar.validWord_iff n w).mpr ⟨((decorations_exact w n).mp h).1, ((decorations_exact w n).mp h).2.1⟩

def lowerIndex (es : List WebMu.Word) (v : WebMu.Word)
    (he : ∀ e ∈ es, e ∈ decorations 9) (hv : v ∈ decorations 6) :
    TensorWord (boundarySigns es.length) :=
  ⟨omegaWord ++ (es.flatten ++ v),by
    simp only [boundarySigns,List.length_append,positive,List.length_replicate]
    exact validWord_append (by decide : validWord 12 omegaWord=true)
      (exterior_word_valid es v (fun w hw => valid_of_mem_decorations (he w hw)) (valid_of_mem_decorations hv))⟩

theorem recode (w : WebMu.Word) (h : ∀ a ∈ w,a<3) : encodeLetters (w.map decodeLetter) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have ha := h a (by simp)
    have ha' : letterCode (decodeLetter a) = a := by
      have : a=0 ∨ a=1 ∨ a=2 := by omega
      rcases this with h|h|h <;> subst a <;> rfl
    change letterCode (decodeLetter a) :: encodeLetters (w.map decodeLetter) = _
    rw [ha',ih (fun a ha => h a (by simp [ha]))]

theorem lowerIndex_word (es : List WebMu.Word) (v : WebMu.Word)
    (he : ∀ e ∈ es, e ∈ decorations 9) (hv : v ∈ decorations 6) :
    (lowerIndex es v he hv).val = encodeLetters (lowerWord es v) := by
  have hs : es.flatten ++ v = encodeLetters (segmentWord es v) := by
    induction es with
    | nil => exact (recode v ((decorations_exact v _).mp hv).2.1).symm
    | cons e es ih =>
      rw [segmentWord,encodeLetters,List.map_append]
      change _ = encodeLetters (e.map decodeLetter) ++ encodeLetters (segmentWord es v)
      rw [recode e ((decorations_exact e _).mp (he e (by simp))).2.1,←ih (fun z hz => he z (by simp [hz]))]
      simp
  change omegaWord ++ (es.flatten ++ v) = encodeLetters (lowerWord es v)
  rw [lowerWord,encodeLetters,List.map_append,hs]; rfl

/-- Actual μ value for every decorated boundary, including incomparable pairs. -/
theorem ordinary_mu (R : BarReferences) (A : AtomicCoordinates R)
    (W : WebCanonical.References R A.toCoordinateReferences) (K : KLReferences)
    (F : TensorKL R A W K) (T : TriangularFKK R A W)
    (es : List WebMu.Word) (v : WebMu.Word) (he : ∀ e ∈ es,e ∈ decorations 9) (hv : v ∈ decorations 6) :
    ordinaryMu K (permutation (lowerWord es v)) (permutation (Words.upper es.length)) =
      weight 2 (exponent true es v) := by
  let k := es.length
  let b := lowerIndex es v he hv
  have coordinate : (W.characterization _).canonical (leadingWord k) b =
      rawTensor omegaWord (es.map encode) (encode v) := by
    rw [←canonical_strip]
    exact circuit_coordinate R A omegaWord es v (by decide)
      (fun e h => valid_of_mem_decorations (he e h)) (valid_of_mem_decorations hv)
  rw [←first_order _ _ he hv,←coordinate]
  by_cases ord : RankLe (permutation (lowerWord es v)) (permutation (Words.upper k))
  · rw [F.dictionary _ _ (positive_boundary k) _ _ b (leadingWord k) (lowerIndex_word es v he hv)
      (encoded_upper k) (lower_content _ _ he hv) (Words.content_upper k) (Words.dominant_upper k) ord]
    exact ordinary_from_linear K _ _ _ (lower_content _ _ he hv) (Words.content_upper k)
      ord (variation_gap _ _ he hv)
  · rw [T.incomparable _ _ (positive_boundary k) _ _ b (leadingWord k) (lowerIndex_word es v he hv)
      (encoded_upper k) (lower_content _ _ he hv) (Words.content_upper k) (Words.dominant_upper k) ord]
    exact ordinaryMu_zero_outside_strict_order K _ _ (fun h => ord h.1)

end MuThree.Strip.Variation

namespace MuThree.Strip.Variation
open WebMu WebMu.Revised WebMu.Revised.Family

theorem decorated_exact (k : Nat) (es : List WebMu.Word) (v : WebMu.Word) :
    (es,v) ∈ decorated k ↔ es.length=k ∧ (∀ e ∈ es,e ∈ decorations 9) ∧ v ∈ decorations 6 := by
  induction k generalizing es with
  | zero =>
    cases es <;> simp [decorated]
  | succ k ih =>
    cases es with
    | nil => simp [decorated]
    | cons e es =>
      simp [decorated,List.mem_flatMap,ih]
      grind

theorem ordinary_mu_mass (R : Bar.BarReferences) (A : Bar.AtomicCoordinates R)
    (W : WebCanonical.References R A.toCoordinateReferences) (K : KLReferences)
    (F : TensorKL R A W K) (T : TriangularFKK R A W) (k : Nat) :
    ((decorated k).map (fun (es,v) => ordinaryMu K (permutation (lowerWord es v))
      (permutation (Words.upper k)))).sum = (4:Int)^k := by
  rw [←mass k]
  unfold polynomialValue
  congr 1
  apply List.map_congr_left
  rintro ⟨es,v⟩ h
  obtain ⟨rfl,he,hv⟩ := (decorated_exact _ _ _).mp h
  exact ordinary_mu R A W K F T es v he hv

end MuThree.Strip.Variation
