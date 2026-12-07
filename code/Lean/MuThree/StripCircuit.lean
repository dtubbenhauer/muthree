import MuThree.Strip
import MuThree.StripWords
import WebMu.Revised.Labels
import WebMu.Revised.OriginalBar
import WebMu.Revised.CircuitRealization
import WebMu.Revised.WebCanonical

/-! The raw 28-state contraction is evaluated by a typed spider circuit.
The new top cap has two summands, corresponding to the upper and scalar
sectors. The companion's realization theorem derives coordinates for an
arbitrary such circuit from the individual vertex maps. -/
namespace MuThree.Strip
open WebMu WebMu.Revised WebMu.Revised.Algebra WebMu.Revised.Bar
open WebMu.Revised.WebCanonical

def boundarySigns (k : Nat) := positive 12 ++ exterior k

def mainCap : Circuit (positive 3) (positive 12) := .down _ _ prefixProgram prefix_types
def scalarCap : Circuit [] (positive 12) := .neg (.tensor tauTwoCircuit tauTwoCircuit)

def stripCircuit (k : Nat) : Circuit [] (boundarySigns k) :=
  .add (.compose (interfaceCircuit k).1 (.tensor mainCap (.identity (exterior k))))
    (.compose (interfaceCircuit k).2 (.tensor scalarCap (.identity (exterior k))))

theorem scalarCap_correct : sameEntries (evalSparse scalarCap []) (rawPrefix 27) = true := by
  native_decide

theorem mainCap_correct (i : Fin 27) :
    evalSparse mainCap (triple i) = rawPrefix i.val := by
  simp [mainCap,evalSparse,rawPrefix,i.isLt]

theorem circuit_coordinate (R : BarReferences) (A : AtomicCoordinates R)
    (o : WebMu.Word) (es : List WebMu.Word) (v : WebMu.Word)
    (ho : validWord 12 o = true) (he : ∀ w ∈ es, validWord 9 w = true)
    (hv : validWord 6 v = true) :
    A.coord _ (R.interpret (stripCircuit es.length) R.vacuum) (o++(es.flatten++v)) =
      rawTensor o (es.map encode) (encode v) := by
  let C := A.toCoordinateReferences
  have hc := circuit_interface_coordinates R C es v he hv
  have hw := exterior_word_valid es v he hv
  change C.coord _ (R.add _ _ _) _ = _
  rw [C.coord_add]
  change C.coord _ (R.interpret (.tensor mainCap (.identity _))
      (R.interpret (interfaceCircuit es.length).1 R.vacuum)) _ +
    C.coord _ (R.interpret (.tensor scalarCap (.identity _))
      (R.interpret (interfaceCircuit es.length).2 R.vacuum)) _ = _
  rw [coord_tensor_triple R C mainCap (exterior es.length) _ o _ ho hw,
    coord_tensor_scalar R C scalarCap (exterior es.length) _ o _ ho hw,
    rawTensor, pairing, show interfaceIndices = List.finRange 28 from rfl, total_fin28]
  have upper_eq (i : Fin 27) := hc.1 i
  simp only [mainCap_correct, sameEntries_getD _ _ scalarCap_correct o]
  change total _ (fun i : Fin 27 => _ * upperCoordinate R C es v i) +
      _ * lowerCoordinate R C es v = _
  simp only [upper_eq, hc.2]; rfl

theorem valid_split (n m : Nat) (w : WebMu.Word) (h : validWord (n+m) w = true) :
    validWord n (w.take n) = true ∧ validWord m (w.drop n) = true := by
  rw [Bar.validWord_iff] at h ⊢
  refine ⟨⟨by simp [h.1],fun a ha => h.2 a (List.mem_of_mem_take ha)⟩,?_⟩
  rw [Bar.validWord_iff]
  exact ⟨by simp [h.1],fun a ha => h.2 a (List.mem_of_mem_drop ha)⟩

theorem cut_exterior (k : Nat) (w : WebMu.Word) (h : validWord (exterior k).length w = true) :
    ∃ (es : List WebMu.Word) (v : WebMu.Word), es.length=k ∧ (∀ e ∈ es, validWord 9 e = true) ∧
      validWord 6 v = true ∧ w = es.flatten ++ v := by
  induction k generalizing w with
  | zero => exact ⟨[],w,rfl,by simp,h,rfl⟩
  | succ k ih =>
    have hs := valid_split 9 (exterior k).length w (by simpa only [exterior,List.length_append,positive,List.length_replicate] using h)
    obtain ⟨es,v,hlen,hes,hv,hw⟩ := ih _ hs.2
    refine ⟨w.take 9 :: es,v,by simp [hlen],?_,hv,?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl|ht
      · exact hs.1
      · exact hes e ht
    · rw [List.flatten_cons,List.append_assoc,← hw,List.take_append_drop]

theorem cut_full (k : Nat) (w : TensorWord (boundarySigns k)) :
    ∃ (o : WebMu.Word) (es : List WebMu.Word) (v : WebMu.Word), es.length=k ∧ validWord 12 o = true ∧
      (∀ e ∈ es, validWord 9 e = true) ∧ validWord 6 v = true ∧ w.val=o++(es.flatten++v) := by
  have hs := valid_split 12 (exterior k).length w.val (by simpa only [boundarySigns,List.length_append,positive,List.length_replicate] using w.property)
  obtain ⟨es,v,hlen,hes,hv,hw⟩ := cut_exterior k _ hs.2
  exact ⟨w.val.take 12, es, v, hlen,hs.1,hes,hv, by rw [←hw,List.take_append_drop]⟩

def leadingWord (k : Nat) : TensorWord (boundarySigns k) :=
  ⟨leading ++ ((List.replicate k WebMu.Revised.wordU).flatten ++ WebMu.Revised.wordV),by
    simp only [boundarySigns,List.length_append,positive,List.length_replicate]
    apply validWord_append (n:=12) (k:=(exterior k).length) (by decide)
    have hv := exterior_word_valid (List.replicate k WebMu.Revised.wordU) WebMu.Revised.wordV
      (fun e he => by have := (List.mem_replicate.mp he).2; subst e; decide) (by decide)
    simpa using hv⟩

theorem decoded_constant (o : WebMu.Word) (es : List WebMu.Word) (v : WebMu.Word)
    (ho : validWord 12 o = true) (he : ∀ e ∈ es, validWord 9 e = true)
    (hv : validWord 6 v = true) :
    (o = leading ∧ es.map encode = List.replicate es.length (encode WebMu.Revised.wordU) ∧ encode v = encode WebMu.Revised.wordV)
      ↔ o ++ (es.flatten ++ v) = (leadingWord es.length).val := by
  have hu : validWord 9 WebMu.Revised.wordU = true := by decide
  have ht : validWord 6 WebMu.Revised.wordV = true := by decide
  have ed {n : Nat} {a b : WebMu.Word} (ha : validWord n a = true)
      (hb : validWord n b = true) : encode a = encode b ↔ a = b := by
    rw [Bar.validWord_iff] at ha hb
    exact encode_eq_iff_fixed_length _ _ ha.2 hb.2 (ha.1.trans hb.1.symm)
  have map_iff : es.map encode = List.replicate es.length (encode WebMu.Revised.wordU) ↔
      es = List.replicate es.length WebMu.Revised.wordU := by
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [List.map_cons, List.length_cons, List.replicate_succ, List.cons.injEq]
      rw [ed (he _ (by simp)) hu, ih (fun z hz => he z (by simp [hz]))]
  rw [map_iff,ed hv ht]
  change _ ↔ o ++ (es.flatten ++ v) = leading ++ ((List.replicate es.length WebMu.Revised.wordU).flatten ++ WebMu.Revised.wordV)
  constructor
  · rintro ⟨rfl,h,rfl⟩
    rw [← h]
  · intro h
    have p := List.append_inj h ((Bar.validWord_iff _ _).mp ho).1
    have t := List.append_inj' p.2 ((Bar.validWord_iff _ _).mp hv).1
    refine ⟨p.1,flatten_fixed_injective _ _ (fun e he' => ((Bar.validWord_iff _ _).mp (he e he')).1)
      (fun e he' => by have := (List.mem_replicate.mp he').2; subst e; rfl) (by simp) t.1,t.2⟩

theorem canonical_strip (R : BarReferences) (A : AtomicCoordinates R)
    (W : WebCanonical.References R A.toCoordinateReferences) (k : Nat) :
    circuitCoordinates R A.toCoordinateReferences (stripCircuit k) =
      (W.characterization _).canonical (leadingWord k) := by
  apply (W.characterization _).unique
  · exact circuitCoordinates_fixed R A.toCoordinateReferences W (stripCircuit k)
  constructor
  · intro w d hd
    obtain ⟨o,es,v,hlen,ho,he,hv,hw⟩ := cut_full k w
    subst k
    change coefficient (A.coord _ (R.interpret (stripCircuit _) R.vacuum) w.val) d = 0
    rw [hw,circuit_coordinate R A o es v ho he hv,← original_equals_gauged]
    exact WebMu.Revised.coeff_positive _ (unique_leading _ _ _).1 d hd
  · intro w
    obtain ⟨o,es,v,hlen,ho,he,hv,hw⟩ := cut_full k w
    subst k
    change coefficient (A.coord _ (R.interpret (stripCircuit _) R.vacuum) w.val) 0 = _
    rw [hw,circuit_coordinate R A o es v ho he hv,← original_equals_gauged]
    change Laurent.coeff _ 0 = _
    rw [(unique_leading _ _ _).2,List.length_map]
    have ht := decoded_constant o es v ho he hv
    rw [←hw] at ht
    by_cases eq : w = leadingWord es.length
    · rw [if_pos (ht.mpr (congrArg Subtype.val eq)), if_pos eq]
    · rw [if_neg (fun h => eq (Subtype.ext (ht.mp h))), if_neg eq]

end MuThree.Strip
