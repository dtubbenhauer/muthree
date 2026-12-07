import MuThree.StripSingleData

/-! Proposition 6D.1 at n=1, for the true standard coordinates and actual
minimum representatives. Only degrees ≥−1 need survive the six forks. -/
namespace MuThree.StripMass.SingleKL
open WebMu WebMu.Laurent WebMu.Revised WebMu.Revised.Algebra WebMu.Revised.Bar
open WebMu.Revised.Family WebMu.Revised.WebCanonical
open MuThree.Strip MuThree.Strip.Minimal MuThree.StripMass.Circuits

set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] web matching fork

local instance : LawfulBEq Letter where
  eq_of_beq := by intro a b; cases a <;> cases b <;> decide
  rfl := by intro a; cases a <;> decide

attribute [local irreducible] small signedCoords

theorem upper_content : Balanced upperWord 6 := by intro t; cases t <;> decide
theorem upper_dominant : Dominant upperWord := by unfold Dominant; decide
theorem upper_encoded : upperIndex.val=encodeLetters upperWord := by decide

theorem prune_correct (R : BarReferences) (A : AtomicCoordinates R) (w : TensorWord (forkSigns oneData.output))
    (d : Int) (hd : -1≤d) : coeff (small.getD w.val []) d = coeff ((evalSparse correctedSingle []).getD w.val []) d := by
  unfold small signedCoords
  exact fork_prune R A (-1) oneData.output (evalSparse signedB []) (A.circuit_matrix signedB [] (by decide)).1 w.val w.property d hd

theorem web_leading (R : BarReferences) (A : AtomicCoordinates R) :
    let f : Circuit [] (forkSigns oneData.output) := .compose (web oneData) (fork oneData.output)
    coeff ((evalSparse f []).getD lead []) 0=1 ∧
    ∀ w : WebMu.Word, w<lead → ofList ((evalSparse f []).getD w [])=0 := by
  dsimp only
  constructor
  · have support := (A.circuit_matrix (web oneData) [] (by decide)).1
    have h := fork_image R A oneData.output (evalSparse (web oneData) []) support lead upperIndex.property
    have e : unfork oneData.output lead=some ([0,0,0,0,1,1,1,1,2,2,2,2],0) := by decide
    rw [e] at h
    change coefficient (ofList ((bindSparse _ _).getD lead [])) 0=1
    rw [h]; change coefficient (1*ofList _) 0=1
    rw [poly_one_mul]
    exact web_support_check.2
  · intro w hw
    change ofList ((bindSparse _ _).getD w [])=0
    rw [bindSparse_poly]
    apply total_eq_zero_of_each
    rintro ⟨u,p⟩ hu
    have check := List.all_eq_true.mp web_support_check.1 (u,p) hu
    have z : (evalSparse (fork oneData.output) u).getD w []=[] := by
      apply Classical.byContradiction
      intro nz
      have ok := map_valid_nonzero _ (fun w => decide (lead≤w)) check w nz
      exact (of_decide_eq_true ok) hw
    change ofList ((evalSparse (fork oneData.output) u).getD w []) * ofList p=0
    rw [z,ofList_empty,poly_zero_mul]

theorem single_canonical (R : BarReferences) (A : AtomicCoordinates R)
    (W : WebCanonical.References R A.toCoordinateReferences) :
    circuitCoordinates R A.toCoordinateReferences correctedSingle=(W.characterization _).canonical upperIndex := by
  apply (W.characterization _).unique
  · exact circuitCoordinates_fixed R A.toCoordinateReferences W correctedSingle
  constructor
  · intro w d hd
    rw [circuitCoordinates_evaluation,coefficient_ofList,←prune_correct R A w d (by omega)]
    exact coeff_positive _ (bounded_nonpositive _ (allEntries_getD _ _ compact_check.2.1 (fun _ => rfl) _)) d hd
  · intro w
    rw [circuitCoordinates_evaluation,coefficient_ofList,←prune_correct R A w 0 (by decide)]
    simpa [upperIndex,Subtype.ext_iff] using (singleConstant_getD _ _ compact_check.2.2.1 w.val)

def atWord (a : Family.Word) := coeff (small.getD (encodeLetters a) []) (-1)

theorem indicator (a : Family.Word) : atWord a = if a∈ones small then 1 else 0 := by
  have eq : a∈ones small ↔ atWord a=1 := by
    constructor
    · intro h
      obtain ⟨⟨w,p⟩,hm,rfl⟩ := List.mem_map.mp h
      obtain ⟨hm,deg⟩ := List.mem_filter.mp hm
      have hv := List.all_eq_true.mp compact_check.1 (w,p) hm
      have valid : validWord 18 w=true := by
        change validLinear w p=true at hv; simp [validLinear] at hv; exact hv.1
      rw [atWord,Variation.recode w ((Bar.validWord_iff _ _).mp valid).2,entry_lookup _ _ _ hm]
      exact of_decide_eq_true deg
    · intro h
      cases e : small[encodeLetters a]? with
      | none => simp [atWord,Std.HashMap.getD_eq_getD_getElem?,e,coeff] at h
      | some p =>
        have mem := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr e
        have val : coeff p (-1)=1 := by simpa [atWord,Std.HashMap.getD_eq_getD_getElem?,e] using h
        exact List.mem_map.mpr ⟨(encodeLetters a,p),List.mem_filter.mpr ⟨mem,decide_eq_true val⟩,decode_encodeLetters a⟩
  by_cases h : a∈ones small
  · rw [if_pos h]; exact eq.mp h
  · rw [if_neg h]
    have notOne : atWord a≠1 := fun e => h (eq.mpr e)
    cases e : small[encodeLetters a]? with
    | none => simp [atWord,Std.HashMap.getD_eq_getD_getElem?,e,coeff]
    | some p =>
      have mem := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr e
      have valid := List.all_eq_true.mp compact_check.1 (encodeLetters a,p) mem
      have two : coeff p (-1)=0 ∨ coeff p (-1)=1 := by
        change validLinear (encodeLetters a) p=true at valid; simp [validLinear] at valid; exact valid.2
      simp only [atWord,Std.HashMap.getD_eq_getD_getElem?,e,Option.getD_some] at notOne ⊢
      exact two.resolve_right notOne

private theorem indicator_sum {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (xs ys : List α) (hx : xs.Nodup) (hy : ys.Nodup)
    (inc : ∀ y∈ys,y∈xs) : (xs.map (fun x => if x∈ys then (1:Int) else 0)).sum=ys.length := by
  let zs := xs.filter (fun x => x∈ys)
  have count : (xs.map (fun x => if x∈ys then (1:Int) else 0)).sum=zs.length := by
    unfold zs; clear inc hx hy zs
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      by_cases h : a∈ys <;> simp [h,ih] <;> omega
  rw [count]
  apply congrArg (fun t : Nat => (t:Int))
  apply List.Perm.length_eq
  rw [List.perm_iff_count]
  intro a
  have nd : zs.Nodup := List.Pairwise.filter _ hx
  rw [nd.count,hy.count]
  by_cases h : a∈ys <;> simp [zs,h,inc]

private theorem word_index (a : Family.Word) (ha : Balanced a 6) :
    validWord (forkSigns oneData.output).length (encodeLetters a)=true := by
  apply (Bar.validWord_iff _ _).mpr
  constructor
  · have ht:=total_counts a; rw [ha,ha,ha] at ht; change (a.map letterCode).length=18; simp; omega
  · intro j hj; obtain ⟨t,_,rfl⟩:=List.mem_map.mp hj; cases t <;> decide

theorem ordinary_at_word (R : BarReferences) (A : AtomicCoordinates R)
    (W : WebCanonical.References R A.toCoordinateReferences) (K : KLReferences)
    (F : TensorKL R A W K) (T : Variation.TriangularFKK R A W)
    (P : RightParabolicTerms K) (H : PolynomialParabolic K) (a : Family.Word) (ha : Balanced a 6) :
    ordinaryMu K (permutation a) upperPermutation=atWord a := by
  let word : TensorWord (forkSigns oneData.output) := ⟨encodeLetters a,word_index a ha⟩
  unfold upperPermutation
  rw [all_ordinary_linear R A W K F T P H 6 _ single_size a upperWord word upperIndex rfl upper_encoded
    ha upper_content upper_dominant,←single_canonical R A W,circuitCoordinates_evaluation,coefficient_ofList]
  exact (prune_correct R A word (-1) (by decide)).symm

theorem sixty_six (R : BarReferences) (A : AtomicCoordinates R)
    (W : WebCanonical.References R A.toCoordinateReferences) (K : KLReferences)
    (F : TensorKL R A W K) (T : Variation.TriangularFKK R A W)
    (P : RightParabolicTerms K) (H : PolynomialParabolic K) :
    (∀ x, Minimum 6 x → ordinaryMu K x upperPermutation=0 ∨ ordinaryMu K x upperPermutation=1) ∧
    (((minima 6).map (fun x => ordinaryMu K x upperPermutation)).count 1:Int)=66 ∧
    ((minima 6).map (fun x => ordinaryMu K x upperPermutation*ordinaryMu K x upperPermutation)).sum=66 := by
  have incl (w : Family.Word) (h : w∈ones small) : w∈balancedWords 6 := by
    have hw := List.all_eq_true.mp compact_check.2.2.2.2.2 w h
    apply (balanced_mem _ _).mpr; intro t
    simp only [balancedSix,Bool.and_eq_true,decide_eq_true_eq] at hw
    cases t <;> simp_all
  have first : ((balancedWords 6).map atWord).sum=66 := by
    rw [funext indicator,indicator_sum _ _ (balanced_nodup 6) compact_check.2.2.2.2.1 incl,compact_check.2.2.2.1]
    rfl
  have squared (w : Family.Word) : atWord w*atWord w=atWord w := by
    rw [indicator]; split <;> decide
  exact distribution_of_moments K 6 upperPermutation atWord
    (fun w hw => (ordinary_at_word R A W K F T P H w ((balanced_mem _ _).mp hw)).symm) 66 first
    (by simpa only [squared] using first)

end MuThree.StripMass.SingleKL
