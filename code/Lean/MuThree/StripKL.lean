import MuThree.StripCircuit

/-!
Theorem 1E.2 with the concrete permutations, in both parities.
The uniform external statements are the bar and primitive-coordinate laws
of the spider, the bar/lattice characterization of the dual canonical basis,
and the KL support/Deodhar and FKK dictionaries. No reference field states an
identity for the strip family. For FKK use Theorem 2.5′ together with (1.4),
(1.6), (2.16), (2.17), and the minimum right-coset representatives.
-/
namespace MuThree.Strip
open WebMu WebMu.Laurent WebMu.Revised WebMu.Revised.Algebra WebMu.Revised.Bar
open WebMu.Revised.WebCanonical WebMu.Revised.Family

/-- FKK's uniform change of basis on all-positive, balanced tensor words.
The standard tensor-basis convention reads C positions, B positions, then A
positions; the power in substituteKL uses the companion's reciprocal variable. -/
structure TensorKL (R : BarReferences) (A : AtomicCoordinates R)
    (W : WebCanonical.References R A.toCoordinateReferences) (K : KLReferences) : Prop where
  dictionary : ∀ n (s : Signs), s = positive (3*n) →
    ∀ (a c : Family.Word) (aw cw : TensorWord s),
      aw.val = encodeLetters a → cw.val = encodeLetters c →
      Balanced a n → Balanced c n → Dominant c →
      RankLe (permutation a) (permutation c) →
      (W.characterization s).canonical cw aw =
        ofList (substituteKL ((coxeterLength (permutation c) : Int) - coxeterLength (permutation a))
          (K.parabolic n (permutation a) (permutation c)))

theorem positive_boundary (k : Nat) : boundarySigns k = positive (3 * Words.half k) := by
  have h : ∀ m, exterior m = positive (9*m+6) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [exterior, ih, positive, positive, positive, List.replicate_append_replicate]
      congr 1; omega
  rw [boundarySigns,h,positive,positive,positive,List.replicate_append_replicate]
  congr 1; unfold Words.half; omega

theorem encoded_upper (k : Nat) : (leadingWord k).val = encodeLetters (Words.upper k) := by
  unfold Words.upper Words.upperPrefix
  simp only [encodeLetters,List.map_append]
  change _ = encodeLetters Words.S ++ encodeLetters (wordPower U k) ++ encodeLetters V₀
  rw [map_wordPower,List.append_assoc]; rfl

def lowerCut (second : Bool) (k : Nat) : TensorWord (boundarySigns k) :=
  ⟨omegaWord ++ ((List.replicate k WebMu.Revised.wordBlock).flatten ++
      (if second then otherEnd else WebMu.Revised.wordEnd)),by
    simp only [boundarySigns,List.length_append,positive,List.length_replicate]
    apply validWord_append (n:=12) (by decide)
    have hword : validWord 6 (if second then otherEnd else WebMu.Revised.wordEnd) = true := by
      cases second <;> decide
    have h := exterior_word_valid (List.replicate k WebMu.Revised.wordBlock) _
      (fun e he => by have := (List.mem_replicate.mp he).2; subst e; decide) hword
    simpa using h⟩

theorem encoded_lower (s : Bool) (k : Nat) : (lowerCut s k).val = encodeLetters (Words.lower s k) := by
  unfold Words.lower Words.lowerPrefix
  rw [wordPower_add,wordPower_mul]
  simp only [encodeLetters,List.map_append]
  change _ = encodeLetters (wordPower ABC 4) ++ encodeLetters (wordPower (wordPower ABC 3) k)
    ++ encodeLetters (if s then Words.end₂ else Words.end₁)
  rw [map_wordPower (wordPower ABC 3) k,List.append_assoc]
  cases s <;> rfl

theorem lower_coordinate (R : BarReferences) (A : AtomicCoordinates R)
    (W : WebCanonical.References R A.toCoordinateReferences) (s : Bool) (k : Nat) :
    (W.characterization _).canonical (leadingWord k) (lowerCut s k) =
      rawTensor omegaWord (List.replicate k repeatedBlock) (endCode s) := by
  rw [← canonical_strip]
  have specialize (es : List WebMu.Word) (n : Nat) (hn : es.length = n)
      (he : ∀ e ∈ es, validWord 9 e = true) :
      A.coord _ (R.interpret (stripCircuit n) R.vacuum)
        (omegaWord ++ (es.flatten ++ if s then otherEnd else WebMu.Revised.wordEnd)) =
        rawTensor omegaWord (es.map encode) (endCode s) := by
    subst n
    exact circuit_coordinate R A _ es _ (by decide) he (by cases s <;> decide)
  have h := specialize (List.replicate k WebMu.Revised.wordBlock) k (by simp)
    (fun e he => by have := (List.mem_replicate.mp he).2; subst e; decide)
  simpa only [List.map_replicate] using h

theorem even_substitution (p : Laurent) (δ : Nat) (h : δ%2=0) :
    coeff (substituteKL δ p) (-1) = 0 := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    have hn : 2*e.1 - (δ:Int) ≠ -1 := by omega
    simpa [substituteKL,coeff,hn] using ih

/-- Deodhar's nonidentity terms vanish in the critical degree by the usual
strict-pair degree bound. This lemma applies to any pair with gap at least three. -/
theorem ordinary_from_linear (K : KLReferences) (n : Nat) (a c : Family.Word)
    (ha : Balanced a n) (hc : Balanced c n)
    (hle : RankLe (permutation a) (permutation c))
    (hgap : coxeterLength (permutation a) + 3 ≤ coxeterLength (permutation c)) :
    ordinaryMu K (permutation a) (permutation c) =
      coeff (substituteKL ((coxeterLength (permutation c) : Int) - coxeterLength (permutation a))
        (K.parabolic n (permutation a) (permutation c))) (-1) := by
  classical
  let x := permutation a
  let y := permutation c
  let δ := coxeterLength y - coxeterLength x
  let j := (δ-1)/2
  have hh : 3 ≤ δ := by dsimp [δ,x,y]; omega
  have he : (coxeterLength y : Int) - coxeterLength x = (δ : Int) := by
    dsimp [δ,x,y]; omega
  have hne : x ≠ y := by
    intro h
    have hn := congrArg coxeterLength h
    change coxeterLength x + 3 ≤ coxeterLength y at hgap
    omega
  change ordinaryMu K x y = coeff (substituteKL _ (K.parabolic n x y)) (-1)
  rw [he]
  by_cases odd : δ%2=1
  · have hd : δ=2*j+1 := by dsimp [j]; omega
    have hdi : (δ:Int)=2*(j:Int)+1 := by omega
    rw [substituteKL_coefficient _ _ _ hdi]
    have hs : ∀ u ∈ K.terms n x y,
        KLTop.OrdinarySupport δ u.2 (fun d => coeff (K.ordinary u.1 y) (d:Int)) := by
      intro u hu d hz
      have hl := K.length_additive n a c ha hc u hu
      change coxeterLength u.1 = coxeterLength x + u.2 at hl
      obtain heq | ht := K.ordinary_support u.1 y d hz
      · left
        have hlen := congrArg coxeterLength heq.1
        dsimp [δ] at *; omega
      · right; dsimp [δ] at *; omega
    have out := KLTop.top_transfer (K.terms n x y) Prod.snd
      (fun u d => coeff (K.ordinary u.1 y) (d:Int)) (fun d => coeff (K.ordinary x y) (d:Int))
      (fun d => coeff (K.parabolic n x y) (d:Int)) δ j hd hh
      (K.nonidentity n a c ha hc) hs (K.alternating n a c ha hc hle j)
    exact (if_pos ⟨hle,hne,odd⟩).trans out.symm
  · rw [even_substitution _ _ (by omega)]
    exact if_neg (fun hp => odd hp.2.2)

theorem mu_at_lower (R : BarReferences) (A : AtomicCoordinates R)
    (W : WebCanonical.References R A.toCoordinateReferences) (K : KLReferences)
    (F : TensorKL R A W K) (s : Bool) (k : Nat) :
    ordinaryMu K (permutation (Words.lower s k)) (permutation (Words.upper k)) =
      coefficient (rawTensor omegaWord (List.replicate k repeatedBlock) (endCode s)) (-1) := by
  have ord := Words.perm_order s k
  have hl := Words.length_gap s k
  have hg : coxeterLength (permutation (Words.lower s k))+3 ≤ coxeterLength (permutation (Words.upper k)) := by
    cases s <;> simp at hl <;> omega
  have hdict := F.dictionary (Words.half k) _ (positive_boundary k)
    _ _ (lowerCut s k) (leadingWord k) (encoded_lower s k) (encoded_upper k)
    (Words.content_lower s k) (Words.content_upper k) (Words.dominant_upper k) ord
  rw [←lower_coordinate R A W,hdict]
  exact ordinary_from_linear K _ _ _ (Words.content_lower s k) (Words.content_upper k) ord hg

/-- Theorem 1E.2, with both ordinary μ-coefficients at their actual permutations. -/
theorem ordinary_mu_pair (R : BarReferences) (A : AtomicCoordinates R)
    (W : WebCanonical.References R A.toCoordinateReferences) (K : KLReferences)
    (F : TensorKL R A W K) (k : Nat) :
    (ordinaryMu K (permutation (Words.lower false k)) (permutation (Words.upper k)),
     ordinaryMu K (permutation (Words.lower true k)) (permutation (Words.upper k))) =
      if k%2=0 then (0,(2:Int)^(k/2)) else ((2:Int)^((k+1)/2),0) := by
  rw [mu_at_lower R A W K F false k,mu_at_lower R A W K F true k]
  exact strip_linear_coefficients k

end MuThree.Strip
