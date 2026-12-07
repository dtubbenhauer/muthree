import MuThree.BinaryGeometryFitting

/-! ## The order of the rail gadgets

One ear occurs at each A and one new rung at each D. The fold into runs
preserves the original order, including initial D, trailing D, empty runs,
and the final cap. Each internal gadget occurs exactly once in the schedule.
-/
namespace MuThree.BinaryGeometry.Schedule
open BinaryRail MuThree.BinaryGeometry.Cells

inductive Tag where
  | A (gap ear : Nat)
  | D (gap : Nat)
  deriving DecidableEq, Repr

def Tag.move : Tag → Move
  | .A _ _ => .A
  | .D _ => .D

def ears (gap h : Nat) : List Tag := (List.range h).map (Tag.A gap)

def tags (gap : Nat) : List Nat → List Tag
  | [] => []
  | h::hs => ears gap h ++ (if hs.isEmpty then [] else [Tag.D gap]) ++ tags (gap+1) hs

def erase : List Nat → List Move
  | [] => []
  | h::hs => List.replicate h .A ++ (if hs.isEmpty then [] else [.D]) ++ erase hs

theorem map_tags (gap : Nat) (hs : List Nat) : (tags gap hs).map Tag.move = erase hs := by
  induction hs generalizing gap with
  | nil => rfl
  | cons h hs ih =>
    have e : (ears gap h).map Tag.move = List.replicate h .A := by
      change (List.map (Tag.A gap) (List.range h)).map Tag.move = _
      rw [List.map_map]
      change (List.range h).map (fun _ => Move.A) = _
      rw [List.map_const',List.length_range]
    simp only [tags,erase,List.map_append,e,ih]
    cases hs <;> rfl

theorem erase_heights (word : List Move) : erase (heights word)=word := by
  induction word with
  | nil => rfl
  | cons m w ih =>
    cases eq : runs w with
    | mk h hs =>
      cases m <;> simp [heights,runs,eq,erase,List.replicate_succ] at * <;> simp_all

def phases (word : List Move) := tags 0 (heights word)

theorem phase_moves (word : List Move) : (phases word).map Tag.move=word :=
  (map_tags 0 _).trans (erase_heights word)

theorem mem_ears (j h i k : Nat) : Tag.A i k ∈ ears j h ↔ j=i ∧ k<h := by
  simp [ears]
  exact and_comm

theorem mem_D (j : Nat) (hs : List Nat) (i : Nat) :
    Tag.D i ∈ tags j hs ↔ j ≤ i ∧ i+1 < j+hs.length := by
  induction hs generalizing j with
  | nil => simp [tags]; omega
  | cons h hs ih =>
    simp only [tags,List.mem_append,ears,List.mem_map]
    cases hs with
    | nil => simp [tags]
    | cons h' hs =>
      rw [ih]
      simp
      omega

theorem mem_A (j : Nat) (hs : List Nat) (i k : Nat) :
    Tag.A i k ∈ tags j hs ↔ j ≤ i ∧ ∃ h, hs[i-j]?=some h ∧ k<h := by
  induction hs generalizing j with
  | nil => simp [tags]
  | cons h hs ih =>
    simp only [tags,List.mem_append,mem_ears,ih]
    have no : Tag.A i k ∉ (if hs.isEmpty then [] else [Tag.D j]) := by split <;> simp
    by_cases eq : j=i
    · subst j
      simp [show ¬ i+1≤i by omega]
    · by_cases lt : j < i
      · have index : i-j=(i-(j+1))+1 := by omega
        simp [eq,Nat.le_of_lt lt,index,show j+1≤i by omega]
      · simp [eq,show ¬j≤i by omega,show ¬j+1≤i by omega]

theorem tags_nodup (j : Nat) (hs : List Nat) : (tags j hs).Nodup := by
  induction hs generalizing j with
  | nil => simp [tags]
  | cons h hs ih =>
    rw [tags]
    apply List.nodup_append.mpr
    constructor
    · apply List.nodup_append.mpr
      have uniq : (ears j h).Nodup := by
        apply List.pairwise_map.mpr
        exact List.nodup_range.imp (fun ne eq => ne (Tag.A.inj eq).2)
      refine ⟨uniq, ?_, ?_⟩
      · split <;> simp
      · intro a ha b hb eq
        subst b
        obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
        split at hb <;> simp_all
    · refine ⟨ih (j+1),?_⟩
      intro a ha b hb eq
      subst b
      rcases List.mem_append.mp ha with he | hd
      · obtain ⟨k,_,rfl⟩ := List.mem_map.mp he
        have bounds := (mem_A _ _ _ _).mp hb
        omega
      · split at hd <;> simp_all
        subst a
        have bounds := (mem_D _ _ _).mp hb
        omega

def validTag (p : Layout) : Tag → Prop
  | .A j k => j<p.gaps ∧ k<p.height j
  | .D j => j+1<p.gaps

theorem phase_iff (word : List Move) (t : Tag) : t ∈ phases word ↔ validTag (ofWord word) t := by
  cases t with
  | A j k =>
    rw [phases,mem_A]
    simp only [Nat.zero_le,Nat.sub_zero,true_and,validTag,ofWord]
    cases eq : (heights word)[j]? with
    | none =>
      have h := List.getElem?_eq_none_iff.mp eq
      simp
    | some h =>
      have pos := List.getElem?_eq_some_iff.mp eq
      simp [pos.1]
  | D j => simpa [phases,validTag,ofWord] using mem_D 0 (heights word) j

end MuThree.BinaryGeometry.Schedule
