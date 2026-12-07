import Std

/-! Section 4E. Complete subexpression search, including D1 masks. For
each suffix and wire, the backward pass bounds which labels can still
reach that wire. Rejection outside this bound is proved sound below.
Indices in a Gate are zero-based; entries of a permutation are one-based.
-/
namespace MuThree.FlagMasks

abbrev Row (n : Nat) := Vector Nat n
structure Gate (n : Nat) where
  a : Fin n
  b : Fin n
  deriving DecidableEq, Repr

def swapped (m : Gate n) (p : Row n) : Row n := Vector.ofFn fun i =>
  if i=m.a then p[m.b] else if i=m.b then p[m.a] else p[i]

def skip (m : Gate n) (p : Row n) : Int := if p[m.a]<p[m.b] then 1 else -1

def accept (target : Row n) : List (Gate n) → Row n → Int → List Bool → Prop
  | [], p,d,[] => p=target ∧ d=0
  | m::ms,p,d,false::bs => accept target ms p (d+skip m p) bs
  | m::ms,p,d,true::bs => accept target ms (swapped m p) d bs
  | _,_,_,_ => False

def relax (m : Gate n) (masks : Row n) : Row n := Vector.ofFn fun i =>
  if i=m.a ∨ i=m.b then masks[m.a] ||| masks[m.b] else masks[i]

def permits (masks p : Row n) : Bool :=
  (List.finRange n).all fun i => masks[i].testBit p[i]

private theorem permits_iff (s p : Row n) :
    permits s p = true ↔ ∀ i : Fin n, s[i].testBit p[i] = true := by
  have mem (i : Fin n) : i ∈ List.finRange n := List.mem_ofFn.mpr ⟨i,rfl⟩
  simp [permits,mem]

def singletonMasks (target : Row n) : Row n := target.map (2^·)

private theorem relax_skip (g : Gate n) (s p : Row n) (h : permits s p = true) :
    permits (relax g s) p = true := by
  rw [permits_iff] at h ⊢
  intro i
  by_cases a : i=g.a
  · subst i; simp [relax,Nat.testBit_or]; exact Or.inl (h _)
  · by_cases b : i=g.b
    · subst i; simp [relax,Nat.testBit_or]; exact Or.inr (h _)
    · simpa [relax,a,b] using h i

private theorem relax_take (g : Gate n) (s p : Row n) (h : permits s (swapped g p) = true) :
    permits (relax g s) p = true := by
  rw [permits_iff] at h ⊢
  intro i
  by_cases a : i=g.a
  · subst i
    by_cases eq : g.b=g.a
    · have ha := h g.a
      simpa [relax,swapped,Nat.testBit_or,eq] using ha
    · have hb := h g.b
      simp [swapped,eq] at hb
      simp [relax,Nat.testBit_or,hb]
  · by_cases b : i=g.b
    · subst i
      have ha := h g.a
      simp [swapped] at ha
      simp [relax,Nat.testBit_or,ha]
    · simpa [relax,swapped,a,b] using h i

structure Search (n : Nat) where
  bounds : Row n
  results : Row n → Int → List (List Bool)

def compile (target : Row n) : List (Gate n) → Search n
  | [] => ⟨singletonMasks target, fun p d => if p=target ∧ d=0 then [[]] else []⟩
  | m::ms =>
    let tail := compile target ms
    let mask := relax m tail.bounds
    ⟨mask,fun p d => if permits mask p && decide (-(ms.length+1:Int)≤d ∧ d≤(ms.length+1:Int)) then
      ((tail.results p (d+skip m p)).map (false::·)) ++
      ((tail.results (swapped m p) d).map (true::·))
      else []⟩

private theorem viable (target : Row n) (w : List (Gate n)) (p : Row n) (d : Int) (bs : List Bool)
    (h : accept target w p d bs) :
    permits (compile target w).bounds p = true ∧ -(w.length:Int)≤d ∧ d≤(w.length:Int) := by
  induction w generalizing p d bs with
  | nil =>
    cases bs with
    | cons => contradiction
    | nil =>
      obtain ⟨rfl,rfl⟩ := h
      refine ⟨(permits_iff ..).mpr (fun i => ?_),by simp⟩
      simp [compile,singletonMasks]
  | cons m ms ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      cases b with
      | false =>
        obtain ⟨bounds,lo,hi⟩ := ih _ _ _ h
        exact ⟨relax_skip _ _ _ bounds,by simp [skip] at lo hi ⊢; split at lo <;> split at hi <;> omega⟩
      | true =>
        obtain ⟨bounds,lo,hi⟩ := ih _ _ _ h
        exact ⟨relax_take _ _ _ bounds,by simp; omega⟩

theorem search_exact (target : Row n) (w : List (Gate n)) (p : Row n) (d : Int) (bs : List Bool) :
    bs ∈ (compile target w).results p d ↔ accept target w p d bs := by
  induction w generalizing p d bs with
  | nil =>
    cases bs <;> simp only [compile] <;> split <;> simp_all [accept]
  | cons m ms ih =>
    simp only [compile]
    split
    · cases bs with
      | nil => simp [accept]
      | cons b bs =>
        cases b <;> simp [List.mem_append,List.mem_map,ih,accept]
    · rename_i h
      change ¬(permits (relax m (compile target ms).bounds) p && _) = true at h
      simp only [List.not_mem_nil,false_iff]
      intro accepted
      obtain ⟨yes,lo,hi⟩ := viable _ _ _ _ _ accepted
      apply h
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨yes,by simpa using And.intro lo hi⟩

def identity (n : Nat) : Row n := Vector.ofFn fun i => i.val+1

def low3 : Row 13 := #v[1,4,3,2,7,6,5,10,9,8,13,12,11]
def low4 : Row 18 := #v[3,2,1,6,5,4,9,8,7,12,11,10,15,14,13,18,17,16]

/-- All generators and their adjacent slots; no truncating subtractions or
reductions modulo the ambient rank are used when constructing these lists. -/
def word3 : List (Gate 13) :=
  [⟨4,5⟩, ⟨5,6⟩, ⟨6,7⟩, ⟨7,8⟩, ⟨8,9⟩, ⟨9,10⟩, ⟨10,11⟩, ⟨11,12⟩, ⟨9,10⟩, ⟨10,11⟩, ⟨7,8⟩, ⟨8,9⟩, ⟨9,10⟩, ⟨6,7⟩, ⟨7,8⟩, ⟨8,9⟩, ⟨2,3⟩, ⟨3,4⟩, ⟨4,5⟩, ⟨5,6⟩, ⟨6,7⟩, ⟨7,8⟩, ⟨1,2⟩, ⟨2,3⟩, ⟨3,4⟩, ⟨4,5⟩, ⟨5,6⟩, ⟨0,1⟩, ⟨1,2⟩, ⟨2,3⟩]

def mask3 : List Bool :=
  [true, true, false, true, true, false, true, true, false, true, true, false, false, false, false, false, true, false, true, false, false, false, true, true, false, false, false, false, false, false]

theorem unique_mask3 (bs : List Bool) :
    accept low3 word3 (identity 13) 0 bs ↔ bs=mask3 := by
  rw [←search_exact]
  have result : (compile low3 word3).results (identity 13) 0 = [mask3] := by native_decide
  simp [result]

def word4 : List (Gate 18) :=
  [⟨12,13⟩, ⟨13,14⟩, ⟨14,15⟩, ⟨15,16⟩, ⟨16,17⟩, ⟨10,11⟩, ⟨11,12⟩, ⟨12,13⟩, ⟨13,14⟩, ⟨14,15⟩, ⟨15,16⟩, ⟨14,15⟩, ⟨9,10⟩, ⟨10,11⟩, ⟨11,12⟩, ⟨12,13⟩, ⟨13,14⟩, ⟨12,13⟩, ⟨11,12⟩, ⟨7,8⟩, ⟨8,9⟩, ⟨9,10⟩, ⟨10,11⟩, ⟨6,7⟩, ⟨7,8⟩, ⟨8,9⟩, ⟨9,10⟩, ⟨4,5⟩, ⟨3,4⟩, ⟨2,3⟩, ⟨1,2⟩, ⟨0,1⟩, ⟨5,6⟩, ⟨4,5⟩, ⟨3,4⟩, ⟨2,3⟩, ⟨1,2⟩, ⟨2,3⟩, ⟨6,7⟩, ⟨5,6⟩, ⟨4,5⟩, ⟨3,4⟩, ⟨4,5⟩, ⟨5,6⟩, ⟨6,7⟩, ⟨7,8⟩]

def mask4 : List Bool :=
  [true, true, false, true, true, true, false, true, false, false, true, false, true, true, false, false, false, false, false, true, false, false, false, true, true, false, false, true, true, false, true, true, false, true, false, false, true, false, false, false, false, false, false, false, false, false]

theorem unique_mask4 (bs : List Bool) :
    accept low4 word4 (identity 18) 0 bs ↔ bs=mask4 := by
  rw [←search_exact]
  have result : (compile low4 word4).results (identity 18) 0 = [mask4] := by native_decide
  simp [result]

end MuThree.FlagMasks
