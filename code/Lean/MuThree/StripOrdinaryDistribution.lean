import MuThree.StripLeadingChamber
import MuThree.StripWeight

/-! Ordinary KL coefficients of the manuscript's actual all-positive
upper permutation. The squared linear coefficients are recovered from the
second jet using the exact diagonal, then summed over all and only the
minimum right-coset representatives. -/
set_option Elab.async false
namespace MuThree.StripMass.AllTopKL
open WebMu WebMu.Laurent WebMu.Revised WebMu.Revised.Family WebMu.Revised.Family.Letter
open WebMu.Revised.Algebra WebMu.Revised.Bar WebMu.Revised.WebCanonical
open MuThree.StripMoments MuThree.StripMass.UpperLabel MuThree.StripMass.Circuits MuThree.StripMass.JetLaurent
open MuThree.Strip.Minimal MuThree.Strip

attribute [local irreducible] evalSparse corrected signed matchSigned

private theorem encoded_weight (t : Letter) (a : Family.Word) :
    Weight.weight (letterCode t) (positive (encodeLetters a).length) (encodeLetters a)=
      (count t a:Int)-(count C a:Int) := by
  induction a with
  | nil => simp [encodeLetters,positive,Weight.weight,count]
  | cons p a ih =>
    change Weight.weight _ (true::positive (encodeLetters a).length) (letterCode p::encodeLetters a)=_
    cases p <;> cases t <;> simp [count,Weight.weight,Weight.charge,letterCode] at ih ⊢ <;> omega

theorem unbalanced_vanish (R : BarReferences) (A : AtomicCoordinates R) (k : Nat) (w : WebMu.Word)
    (hw : validWord (3*half k) w=true) (notBalanced : ¬Balanced (w.map decodeLetter) (half k)) :
    Circuits.coordinate (corrected k) [] w=0 := by
  let a:=w.map decodeLetter
  have h:= (Bar.validWord_iff _ _).mp hw
  have v : validWord (forkSigns (boundary k)).length w=true := by
    simpa only [all_top_size,positive,List.length_replicate,half] using hw
  have e : encodeLetters a=w := Variation.recode w h.2
  apply Classical.byContradiction;intro nz
  have wt (j : Fin 2) : Weight.weight j (positive (3*half k)) w=0 := by
    have ok : Weight.weight j (forkSigns (boundary k)) w=Weight.weight j [] [] :=
      Classical.byContradiction (fun ne=>nz (Weight.corrected_hom R A k [] w (by decide) v j ne))
    rwa [all_top_size] at ok
  have atColor (t : Letter) (j : Fin 2) (hj : j.val=letterCode t) : (count t a:Int)-(count C a:Int)=0 := by
    rw [←encoded_weight,e,h.1,←hj];exact wt j
  have ha:=atColor .A 0 rfl
  have hb:=atColor .B 1 rfl
  have total:=total_counts a
  have size : a.length=3*half k := by simpa only [a,List.length_map] using h.1
  apply notBalanced;intro t;change count t a=half k
  cases t <;> omega

private theorem linear_projection {α : Type} (l : List α) (f : α→Jet) :
    (StripMoments.sum l f).linear=(l.map (fun i=>(f i).linear)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [StripMoments.sum,plus,List.map_cons,List.sum_cons,ih]
private theorem quadratic_projection {α : Type} (l : List α) (f : α→Jet) :
    (StripMoments.sum l f).quadratic=(l.map (fun i=>(f i).quadratic)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [StripMoments.sum,plus,List.map_cons,List.sum_cons,ih]

def u (k : Nat) (w : WebMu.Word) := atHeight (Circuits.coordinate (corrected k) [] w) 0
def value (k : Nat) (w : Family.Word) := (u k (encodeLetters w)).linear
def countOnes (k : Nat) : Int := 169*3^k+9*((k:Int)+2)-2

private theorem square_entry (R : BarReferences) (A : AtomicCoordinates R) (W : WebCanonical.References R A.toCoordinateReferences)
    (k : Nat) (w : WebMu.Word) (hw : validWord (forkSigns (boundary k)).length w=true) :
    (prod (u k w) (u k w)).quadratic=(u k w).linear*(u k w).linear := by
  let i : TensorWord (forkSigns (boundary k)):=⟨w,hw⟩
  by_cases eq : i=posIndex k
  · have ew:=congrArg Subtype.val eq
    change w=posWord k at ew
    rw [ew];simp only [u,corrected_at_candidate R A]
    decide
  · have d:=(W.characterization _).leading (posIndex k) |>.2 i
    rw [←canonical_at_paper_word R A W k,circuitCoordinates_evaluation,if_neg eq] at d
    change (u k w).constant=0 at d
    change (u k w).constant * (u k w).quadratic + (u k w).linear * (u k w).linear + (u k w).quadratic * (u k w).constant=_
    simp only [d,Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero]

theorem all_moments (R : BarReferences) (A : AtomicCoordinates R) (W : WebCanonical.References R A.toCoordinateReferences) (k : Nat) :
    let ws:=completeWords (3*half k)
    (ws.map (fun w=>(u k w).linear)).sum=countOnes k ∧
      (ws.map (fun w=>(u k w).linear*(u k w).linear)).sum=countOnes k := by
  have raw:=ColoredWords.corrected_moments R A k
  dsimp only at raw ⊢
  obtain ⟨_,first,_,square⟩:=raw
  rw [linear_projection] at first
  rw [quadratic_projection] at square
  have size : (forkSigns (boundary k)).length=3*half k := by rw [all_top_size,positive,List.length_replicate];rfl
  have per : ((completeWords (forkSigns (boundary k)).length).map (fun w=>(prod (u k w) (u k w)).quadratic))=
      ((completeWords (forkSigns (boundary k)).length).map (fun w=>(u k w).linear*(u k w).linear)) :=
    List.map_congr_left (fun w hw=>square_entry R A W k w ((completeWords_mem _ _).mp hw))
  rw [←size]
  exact ⟨first,(congrArg List.sum per).symm.trans square⟩

private theorem remove_zero {α : Type} (xs : List α) (f : α→Int) (P : α→Bool)
    (zero : ∀ x∈xs, P x=false → f x=0) : ((xs.filter P).map f).sum=(xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have tail (w) (hw : w∈xs) := zero w (by simp [hw])
    cases e : P a <;> simp only [List.filter_cons,e,Bool.false_eq_true,if_false,if_true,List.map_cons,List.sum_cons,ih tail]
    rw [zero a (by simp) e,Int.zero_add]

private theorem restrict_basis (n : Nat) (f : WebMu.Word→Int)
    (hz : ∀ w,validWord (3*n) w=true → ¬Balanced (w.map decodeLetter) n → f w=0) :
    ((balancedWords n).map (fun a=>f (encodeLetters a))).sum=((completeWords (3*n)).map f).sum := by
  let P:=fun w : Family.Word=>count A w=n && count B w=n && count C w=n
  let ws:=(completeWords (3*n)).map (List.map decodeLetter)
  have small (w) (hw : w∈ws) (e : P w=false) : f (encodeLetters w)=0 := by
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hw
    have valid:=(completeWords_mem _ _).mp hr
    have inverse:=Variation.recode r ((Bar.validWord_iff _ _).mp valid).2
    rw [inverse]
    apply hz _ valid;intro b
    simp [P,b A,b B,b C] at e
  change ((ws.filter P).map (fun a=>f (encodeLetters a))).sum=_
  rw [remove_zero _ _ _ small]
  simp only [ws,List.map_map,Function.comp_def]
  apply congrArg List.sum;apply List.map_congr_left
  intro w h; exact congrArg f (Variation.recode w ((Bar.validWord_iff _ _).mp ((completeWords_mem _ _).mp h)).2)

private theorem ordinary_at (R : BarReferences) (A : AtomicCoordinates R)
    (W : WebCanonical.References R A.toCoordinateReferences) (K : KLReferences)
    (F : TensorKL R A W K) (T : Variation.TriangularFKK R A W)
    (P : RightParabolicTerms K) (H : PolynomialParabolic K) (k : Nat) (a : Family.Word) (ha : Balanced a (half k)) :
    value k a=ordinaryMu K (permutation a) (upperPerm k) := by
  let s:=forkSigns (boundary k)
  have valid : validWord s.length (encodeLetters a)=true := by
    have hs:=total_counts a
    rw [ha,ha,ha] at hs
    apply (Bar.validWord_iff _ _).mpr
    constructor
    · simp only [s,all_top_size,positive,List.length_replicate,encodeLetters,List.length_map];change a.length=3*half k;omega
    · intro j hj;obtain ⟨t,_,rfl⟩:=List.mem_map.mp hj;cases t <;> decide
  let idx : TensorWord s:=⟨encodeLetters a,valid⟩
  have h:=all_ordinary_linear R A W K F T P H (half k) s (all_top_size k) a (upperFamily k)
    idx (posIndex k) rfl (upper_encoding k) ha (upper_balanced k) (upper_dominant k).1
  rw [←canonical_at_paper_word R A W k,circuitCoordinates_evaluation] at h
  exact h.symm

theorem ordinary_distribution (R : BarReferences) (A : AtomicCoordinates R)
    (W : WebCanonical.References R A.toCoordinateReferences) (K : KLReferences)
    (F : TensorKL R A W K) (T : Variation.TriangularFKK R A W)
    (P : RightParabolicTerms K) (H : PolynomialParabolic K) (k : Nat) :
    (∀ x,Minimum (half k) x → ordinaryMu K x (upperPerm k)=0 ∨ ordinaryMu K x (upperPerm k)=1) ∧
    (((minima (half k)).map (fun x=>ordinaryMu K x (upperPerm k))).count 1:Int)=countOnes k ∧
    ((minima (half k)).map (fun x=>ordinaryMu K x (upperPerm k)*ordinaryMu K x (upperPerm k))).sum=countOnes k := by
  have h:=all_moments R A W k
  dsimp only at h
  have zero (w : WebMu.Word) (v : validWord (3*half k) w=true) (b : ¬Balanced (w.map decodeLetter) (half k)) : (u k w).linear=0 := by
    have e:=unbalanced_vanish R A k w v b
    simp only [u,atHeight,e,coefficient_zero]
  have first:=restrict_basis (half k) (fun w=>(u k w).linear) zero
  have sq:=restrict_basis (half k) (fun w=>(u k w).linear*(u k w).linear)
    (fun w v b=>by dsimp only;rw [zero w v b,Int.zero_mul])
  exact distribution_of_moments K (half k) (upperPerm k) (value k)
    (fun a ha=>ordinary_at R A W K F T P H k a ((balanced_mem _ _).mp ha))
    (countOnes k) (first.trans h.1) (sq.trans h.2)

end MuThree.StripMass.AllTopKL
