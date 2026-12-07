import MuThree.StripKL
import MuThree.StripPrefix

/-! The block and terminal classification of §6C. Each transition is checked
against the full 28-column gauged operator evaluated on the boundary word.
The exponent records the number of weight-two transitions. -/
namespace MuThree.Strip.Variation
open WebMu WebMu.Laurent WebMu.Revised WebMu.Revised.Algebra WebMu.Revised.Family

/-- Length-n words on A,B,C, in tensor order. -/
def ternaryWords : Nat → List WebMu.Word
  | 0 => [[]]
  | n+1 => [0,1,2].flatMap (fun a => (ternaryWords n).map (a :: ·))

theorem mem_ternary (w : WebMu.Word) (n : Nat) :
    w ∈ ternaryWords n ↔ w.length=n ∧ ∀ a ∈ w, a<3 := by
  induction n generalizing w with
  | zero =>
    cases w <;> simp [ternaryWords]
  | succ n ih =>
    cases w with
    | nil => simp [ternaryWords]
    | cons a w =>
      simp [ternaryWords,ih]
      grind

def admissible (w : WebMu.Word) : Bool :=
  let v := w.map decodeLetter
  decide (Safe (0,0) v) && (count .A v == count .B v) && (count .B v == count .C v)

def decorations (n : Nat) := (ternaryWords n).filter admissible

theorem decorations_exact (w : WebMu.Word) (n : Nat) : w ∈ decorations n ↔
    w.length=n ∧ (∀ a ∈ w, a<3) ∧ Dominant (w.map decodeLetter) ∧
    count .A (w.map decodeLetter) = count .B (w.map decodeLetter) ∧
    count .B (w.map decodeLetter) = count .C (w.map decodeLetter) := by
  simp [decorations,mem_ternary,admissible,Dominant]; grind

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem decoration_counts : (decorations 9).length = 42 ∧ (decorations 6).length = 5 ∧
    (decorations 9).Nodup ∧ (decorations 6).Nodup := by native_decide

/-- False is ABC at cut index 5; true is the scalar at index 27. -/
def state (s : Bool) : Fin 28 := if s then 27 else 5

def transition (s : Bool) (w : WebMu.Word) : Option (Bool × Nat) :=
  if w = WebMu.Revised.wordBlock then some (!s, if s then 1 else 0)
  else if s then
    if w = letters "AABBACBCC" ∨ w = letters "AABCBCABC" then some (false,0) else none
  else if w = letters "ABABACBCC" ∨ w = letters "ABACBCABC" ∨ w = letters "ABCAABBCC"
    then some (false,0) else none

def expected (s : Bool) (w : WebMu.Word) (j : Fin 28) : Int :=
  match transition s w with
  | none => 0
  | some (t,e) => if j=state t then 2^e else 0

/-- Keep the compiled column as a single shared argument while inspecting its
42 exterior readouts. -/
@[noinline] def checkColumn (j : Fin 28) (data : Column) : Bool :=
  (decorations 9).all (fun w =>
    coeff (data.getD (5,encode w) []) 0 == expected false w j &&
    coeff (data.getD (27,encode w) []) 0 == expected true w j)

theorem all_blocks_scan : ∀ j : Fin 28, checkColumn j (blockHat j) = true := by native_decide

theorem active_rows (w : WebMu.Word) (h : w ∈ decorations 9) (s : Bool) (j : Fin 28) :
    coeff (blockCoordinate (encode w) (state s) j) 0 = expected s w j := by
  have hw := List.all_eq_true.mp (all_blocks_scan j) w h
  simp only [Bool.and_eq_true,beq_iff_eq] at hw
  cases s
  · exact hw.1
  · exact hw.2

def closes (s : Bool) (w : WebMu.Word) : Bool :=
  w == (if s then otherEnd else WebMu.Revised.wordEnd)

theorem all_tails_scan :
    (decorations 6).all (fun w =>
      (List.finRange 28).all (fun j => coeff (tailCoordinate (encode w) j) 0 == 0) &&
      coeff (tailCoordinate (encode w) 5) (-1) == (if closes false w then (1:Int) else 0) &&
      coeff (tailCoordinate (encode w) 27) (-1) == (if closes true w then (1:Int) else 0)) = true := by
  native_decide

theorem tail_data (w : WebMu.Word) (h : w ∈ decorations 6) :
    (∀ j, coeff (tailCoordinate (encode w) j) 0 = 0) ∧
    (∀ s, coeff (tailCoordinate (encode w) (state s)) (-1) =
      if closes s w then (1:Int) else 0) := by
  have hw := List.all_eq_true.mp all_tails_scan w h
  simp only [Bool.and_eq_true,beq_iff_eq] at hw
  constructor
  · intro j
    exact beq_iff_eq.mp (List.all_eq_true.mp hw.1.1 j (interfaceIndices_mem j))
  · intro s
    cases s
    · exact hw.1.2
    · exact hw.2

def exponent (s : Bool) (es : List WebMu.Word) (v : WebMu.Word) : Option Nat :=
  match es with
  | [] => if closes s v then some 0 else none
  | e::es => (transition s e).bind fun (t,j) => (exponent t es v).map (j+·)

def weight (z : Int) : Option Nat → Int
  | none => 0
  | some j => z^j

def tailProduct (es : List WebMu.Word) (v : WebMu.Word) :=
  wordIterate interfaceIndices blockCoordinate (tailCoordinate (encode v)) (es.map encode)

theorem tail_polynomial (es : List WebMu.Word) (v : WebMu.Word) (j : Fin 28) :
    Nonpositive (tailProduct es v j) :=
  wordIterate_nonpositive _ _ _ blockCoordinate_nonpositive (tailCoordinate_nonpositive _) _ _

theorem tail_no_constant (v : WebMu.Word) (hv : v ∈ decorations 6) (es : List WebMu.Word)
    (j : Fin 28) : coeff (tailProduct es v j) 0 = 0 := by
  induction es generalizing j with
  | nil => exact (tail_data v hv).1 j
  | cons e es ih =>
    change coeff (WebMu.Revised.step _ _ (tailProduct es v) j) 0 = _
    rw [step_constant _ _ _ (blockCoordinate_nonpositive _) (tail_polynomial es v)]
    have h : (fun i => coeff (tailProduct es v i) 0) = fun _ => 0 := funext ih
    rw [h]
    exact congrFun (intStep_zero _ _) j

private theorem power_sum (t : Int) (a b : Nat) : t^(a+b) = t^a*t^b := by
  induction b with
  | zero => simp
  | succ b ih => rw [← Nat.add_assoc,Int.pow_succ,ih,Int.pow_succ,Int.mul_assoc]

private theorem zero_sum {α : Type} (l : List α) : (l.map (fun _ => (0:Int))).sum = 0 := by
  induction l <;> simp_all

theorem tail_first (s : Bool) (es : List WebMu.Word) (v : WebMu.Word)
    (he : ∀ e ∈ es, e ∈ decorations 9) (hv : v ∈ decorations 6) :
    coeff (tailProduct es v (state s)) (-1) = weight 2 (exponent s es v) := by
  induction es generalizing s with
  | nil =>
    change coeff (tailCoordinate (encode v) (state s)) (-1) = _
    rw [(tail_data v hv).2]; unfold exponent
    split <;> rfl
  | cons e es ih =>
    have here := he e (by simp)
    have after : ∀ e ∈ es, e ∈ decorations 9 := fun u hu => he u (by simp [hu])
    change coeff (WebMu.Revised.step _ _ (tailProduct es v) _) (-1) = _
    rw [step_first_of_zero_constant _ _ _ (blockCoordinate_nonpositive _)
      (tail_polynomial es v) (tail_no_constant v hv es)]
    cases ht : transition s e with
    | none =>
      have hz (j : Fin 28) : coeff (blockCoordinate (encode e) (state s) j) 0 = 0 := by
        rw [active_rows e here,expected,ht]
      simp [intStep,hz,exponent,ht,weight,zero_sum]
    | some tj =>
      obtain ⟨t,j⟩ := tj
      have row (i : Fin 28) : coeff (blockCoordinate (encode e) (state s) i) 0 =
          if i=state t then 2^j else 0 := by rw [active_rows e here,expected,ht]
      rw [intStep_closedRow _ interfaceIndices_nodup _ _ _ (interfaceIndices_mem _) _ row,
        ih t after]
      simp only [exponent,ht,Option.bind_some]
      cases hx : exponent t es v <;> simp [weight,power_sum]

/-- The manuscript's actual tensor coefficient for each admissible word, including
the vanishing words. Its exponent is computed by the unique permitted path. -/
theorem first_order (es : List WebMu.Word) (v : WebMu.Word)
    (he : ∀ e ∈ es, e ∈ decorations 9) (hv : v ∈ decorations 6) :
    coefficient (rawTensor omegaWord (es.map encode) (encode v)) (-1) =
      weight 2 (exponent true es v) := by
  rw [←original_equals_gauged]
  change coeff (Laurent.sum (interfaceIndices.map
    (fun i => mul (prefixEntry omegaWord i) (tailProduct es v i)))) (-1) = _
  rw [coeff_sum]; simp only [List.map_map,Function.comp_def]
  have hf : (fun i => coeff (mul (prefixEntry omegaWord i) (tailProduct es v i)) (-1)) =
      fun i => if i=27 then coeff (tailProduct es v i) (-1) else 0 := by
    funext i
    rw [coeff_mul_neg_one _ _ (prefix_polynomial _ _) (tail_polynomial es v _),
      tail_no_constant v hv es,omega_row]
    split <;> simp_all
  rw [hf,sum_delta _ interfaceIndices_nodup,if_pos (interfaceIndices_mem 27)]
  exact tail_first true es v he hv

end MuThree.Strip.Variation

namespace MuThree.Strip.Variation
open WebMu WebMu.Revised

/-- All admissible lists of k exterior middle words and a terminal word,
each indexed by its chosen blocks. -/
def decorated : Nat → List (List WebMu.Word × WebMu.Word)
  | 0 => (decorations 6).map (fun v => ([],v))
  | k+1 => (decorations 9).flatMap (fun e => (decorated k).map (fun (es,v) => (e::es,v)))

def polynomialValue (s : Bool) (k : Nat) (t : Int) : Int :=
  ((decorated k).map (fun (es,v) => weight t (exponent s es v))).sum

private theorem terminal_counts :
    ((decorations 6).filter (closes false)).length = 1 ∧
    ((decorations 6).filter (closes true)).length = 1 := by native_decide

private theorem transfer_histogram :
    ((decorations 9).filter (fun w => transition false w == some (false,0))).length=3 ∧
    ((decorations 9).filter (fun w => transition false w == some (true,0))).length=1 ∧
    ((decorations 9).filter (fun w => transition true w == some (false,0))).length=2 ∧
    ((decorations 9).filter (fun w => transition true w == some (false,1))).length=1 ∧
    (decorations 9).all (fun w =>
      [none,some (false,0),some (true,0)].contains (transition false w) &&
      [none,some (false,0),some (false,1)].contains (transition true w))=true := by native_decide

private theorem count_sum {α : Type} (l : List α) (p : α → Bool) (x : Int) :
    (l.map (fun a => if p a then x else 0)).sum = ((l.filter p).length : Int) * x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases h : p a <;> simp [h,ih,Int.add_mul,Int.add_comm]

private theorem add_sum {α : Type} (l : List α) (f g : α → Int) :
    (l.map (fun a => f a + g a)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih,Int.add_assoc,Int.add_left_comm]

private theorem append_sum (as bs : List Int) : (as++bs).sum=as.sum+bs.sum := by
  induction as with
  | nil => simp
  | cons a as ih => simp [ih,Int.add_assoc]

private theorem flat_sum {α β : Type} (l : List α) (pieces : α → List β) (f : β → Int) :
    ((l.flatMap pieces).map f).sum = (l.map (fun a => ((pieces a).map f).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih,append_sum]

private theorem factor_sum {α : Type} (l : List α) (x : Int) (f : α → Int) :
    (l.map (fun a => x * f a)).sum = x * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,Int.mul_add]

theorem initial_value (s : Bool) (t : Int) : polynomialValue s 0 t = 1 := by
  unfold polynomialValue
  rw [decorated,List.map_map]
  have he : (fun x : WebMu.Word => weight t (exponent s [] x)) =
      fun x => if closes s x then (1:Int) else 0 := by
    funext x; unfold exponent; split <;> rfl
  change ((decorations 6).map (fun x => weight t (exponent s [] x))).sum = _
  rw [he,count_sum]
  cases s
  · rw [terminal_counts.1]; decide
  · rw [terminal_counts.2]; decide

private def weightedNext (k : Nat) (t : Int) : Option (Bool × Nat) → Int
  | none => 0
  | some (s,e) => t^e * polynomialValue s k t

theorem next_sum (s : Bool) (k : Nat) (t : Int) : polynomialValue s (k+1) t =
    ((decorations 9).map (fun w => weightedNext k t (transition s w))).sum := by
  unfold polynomialValue
  rw [decorated,flat_sum]
  congr 1
  apply List.map_congr_left
  intro w _
  simp only [List.map_map]
  cases ht : transition s w with
  | none =>
    change ((decorated k).map (fun (es,v) => weight t (exponent s (w::es) v))).sum = 0
    simp [exponent,ht,weight,zero_sum]
  | some p =>
    obtain ⟨u,j⟩ := p
    change ((decorated k).map (fun (es,v) => weight t (exponent s (w::es) v))).sum = _
    change _ = t^j * ((decorated k).map (fun (es,v) => weight t (exponent u es v))).sum
    rw [←factor_sum]; congr 1
    apply List.map_congr_left
    rintro ⟨es,v⟩ _
    simp only [exponent,ht,Option.bind_some]
    cases h : exponent u es v <;> simp [weight,power_sum]

theorem counting_transfer (k : Nat) (t : Int) :
    polynomialValue false (k+1) t = 3*polynomialValue false k t + polynomialValue true k t ∧
    polynomialValue true (k+1) t = (2+t)*polynomialValue false k t := by
  rcases transfer_histogram with ⟨h1,h2,h3,h4,hs⟩
  constructor
  · rw [next_sum]
    have he : ((decorations 9).map (fun w => weightedNext k t (transition false w))) =
        (decorations 9).map (fun w =>
          (if transition false w == some (false,0) then polynomialValue false k t else 0) +
          (if transition false w == some (true,0) then polynomialValue true k t else 0)) := by
      apply List.map_congr_left
      intro w hw
      have hh := List.all_eq_true.mp hs w hw
      simp only [Bool.and_eq_true] at hh
      have h := hh.1
      simp at h
      rcases h with h|h|h <;> simp [h,weightedNext,Int.pow_succ]
    rw [he,add_sum,count_sum,count_sum,h1,h2]; simp
  · rw [next_sum]
    have he : ((decorations 9).map (fun w => weightedNext k t (transition true w))) =
        (decorations 9).map (fun w =>
          (if transition true w == some (false,0) then polynomialValue false k t else 0) +
          (if transition true w == some (false,1) then t*polynomialValue false k t else 0)) := by
      apply List.map_congr_left
      intro w hw
      have hh := List.all_eq_true.mp hs w hw
      simp only [Bool.and_eq_true] at hh
      have h := hh.2
      simp at h
      rcases h with h|h|h <;> simp [h,weightedNext,Int.pow_succ]
    rw [he,add_sum,count_sum,count_sum,h3,h4]; simp [Int.add_mul]

/-- The power-of-two exponent generating function, evaluated at any integer t. -/
theorem phi_recurrence (k : Nat) (t : Int) :
    polynomialValue true (k+2) t =
      3*polynomialValue true (k+1) t + (2+t)*polynomialValue true k t := by
  rw [(counting_transfer (k+1) t).2,(counting_transfer k t).1,(counting_transfer k t).2]
  grind

theorem phi_one (t : Int) : polynomialValue true 1 t = 2+t := by
  rw [(counting_transfer 0 t).2,initial_value,Int.mul_one]

theorem mass (k : Nat) : polynomialValue true k 2 = (4:Int)^k := by
  have h : polynomialValue false k 2 = (4:Int)^k ∧ polynomialValue true k 2 = (4:Int)^k := by
    induction k with
    | zero => exact ⟨initial_value false 2,initial_value true 2⟩
    | succ k ih =>
      rw [(counting_transfer k 2).1,(counting_transfer k 2).2,ih.1,ih.2,Int.pow_succ]
      grind
  exact h.2

end MuThree.Strip.Variation
