import Applications.FlagMaximalDescent
import Applications.FlagStandardization
import Mathlib.Tactic

/-! Coordinate and order changes in the rectangular case of Kwon §3.1 and
§5.2. The two natural-number entries of an interval are its starting vertex
and its first excluded vertex. The largest representative refines both
partial flags into full flags. -/
namespace MuThree.Application.FlagKwonCoordinates
open PermutationRank FlagLongest DualRSK MuThree.FlagLabels WebMu.Revised.RSKBumping

def flip (r j : ℕ) := 2*r+1-j

/-- Kwon reads each reverse column upwards, starting at the rightmost
one. The barred low alphabet has the reverse of the numerical order.
The ordinary high alphabet keeps its original order. -/
def missing (r : ℕ) (col : List ℕ) := (List.range' 1 r).filter (fun j=>j∉col)
def upper (r : ℕ) (col : List ℕ) := ((List.range' (r+1) r).filter (fun j=>j∈col)).reverse
def lowTable (r : ℕ) (cols : List (List ℕ)) :=
  (cols.reverse.map (missing r)).filter (fun row=>!row.isEmpty)
def highTable (r : ℕ) (cols : List (List ℕ)) :=
  (cols.reverse.map (upper r)).filter (fun row=>!row.isEmpty)

private theorem range_reversed (r : ℕ) :
    (List.range' (r+1) r).reverse.map (flip r) = List.range' 1 r := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.length_map,List.length_reverse,List.length_range'] at hi
    simp [List.getElem_reverse,List.getElem_range',flip]; omega

theorem upper_transformed (r : ℕ) (col : List ℕ) :
    (upper r col).map (flip r)=(List.range' 1 r).filter (fun j=>flip r j∈col) := by
  unfold upper
  rw [←List.filter_reverse,←range_reversed r,List.filter_map]
  congr 1
  apply List.filter_congr
  intro x hx
  have h := List.mem_range'.mp (List.mem_reverse.mp hx)
  obtain ⟨i,hi,eq⟩:=h
  have inv : flip r (flip r x)=x := by simp [flip]; omega
  simp [inv]

theorem transformed (r : ℕ) (cols : List (List ℕ)) :
    lowTable r cols=rawRows false r cols ∧ (highTable r cols).map (List.map (flip r))=rawRows true r cols := by
  constructor
  · rfl
  · unfold highTable rawRows
    simp only [if_true]
    calc
      _ = (((cols.reverse.map (upper r)).map (List.map (flip r))).filter (fun row=>!row.isEmpty)) := by
        have test : ((fun row : List ℕ=>!row.isEmpty) ∘ List.map (flip r)) =
            (fun row : List ℕ=>!row.isEmpty) := by funext q; cases q <;> rfl
        rw [List.filter_map (l:=cols.reverse.map (upper r)) (f:=List.map (flip r)) (p:=fun row=>!row.isEmpty),test]
      _ = _ := by simp [List.map_map,Function.comp_def,upper_transformed,flip]

/-- Cumulative dimensions of a partial flag. Position zero is excluded
from both one-based alphabets. Repeated flag dimensions are allowed. -/
structure Arm (D r : ℕ) where
  block : ℕ→ℕ
  monotone : Monotone block
  positive (i : Fin D) : 0<block (i.val+1)
  bounded (i : Fin D) : block (i.val+1)≤r
  cut : ℕ→ℕ
  initial (i : Fin D) (t : ℕ) : block (i.val+1)≤t ↔ i.val<cut t

def Arm.cuts {D r} (A : Arm D r) := Set.range A.cut

theorem Arm.same {D r} (A : Arm D r) (i j : Fin D) (h : A.block (i.val+1)=A.block (j.val+1)) :
    ∀t,A.cuts t → (i.val<t ↔ j.val<t) := by
  rintro _ ⟨r,rfl⟩
  rw [←A.initial,←A.initial,h]

/-- We read a matrix entry as one interval copy, with multiplicity.
This uses the northwest rank grid and its finite differences, before
appealing to any insertion theorem. -/
def CDF (L : List (ℕ×ℕ)) (a b : ℕ) := L.countP (fun z=>z.1≤a ∧ z.2≤b)

private theorem cell_difference (L : List (ℕ×ℕ)) (a b : ℕ) :
    CDF L (a+1) (b+1)+CDF L a b = CDF L a (b+1)+CDF L (a+1) b + L.count (a+1,b+1) := by
  induction L with
  | nil => simp [CDF]
  | cons z zs ih =>
    obtain ⟨i,j⟩:=z
    simp only [CDF,List.countP_cons,decide_eq_true_eq,List.count_cons] at ih ⊢
    by_cases x : i=a+1 <;> by_cases y : j=b+1 <;>
      simp only [Prod.mk.injEq,beq_iff_eq] <;> split_ifs <;> omega

theorem same_cells {L M : List (ℕ×ℕ)} (positiveL : ∀z∈L,0<z.1 ∧ 0<z.2)
    (positiveM : ∀z∈M,0<z.1 ∧ 0<z.2) (eqn : ∀a b,CDF L a b=CDF M a b) :
    L.Perm M := by
  apply List.perm_iff_count.mpr
  rintro ⟨a,b⟩
  cases a with
  | zero =>
    rw [List.count_eq_zero.mpr (fun h=>(Nat.lt_irrefl 0) (positiveL _ h).1),
      List.count_eq_zero.mpr (fun h=>(Nat.lt_irrefl 0) (positiveM _ h).1)]
  | succ a =>
    cases b with
    | zero =>
      rw [List.count_eq_zero.mpr (fun h=>(Nat.lt_irrefl 0) (positiveL _ h).2),
        List.count_eq_zero.mpr (fun h=>(Nat.lt_irrefl 0) (positiveM _ h).2)]
    | succ b =>
      have u:=cell_difference L a b
      simp only [eqn] at u
      have v:=cell_difference M a b
      omega

/-- The two labels in the order seen by the *full* flags: both left
and right partial increments are numbered increasingly. The true right
quiver endpoint is recovered by reversing the numerical alphabet. -/
def biword {D r : ℕ} (L R : Arm D r) (w : Perm D) :=
  (List.finRange D).map (fun i=>(L.block ((w i).val+1),R.block (i.val+1)))

theorem biword_rank {D r : ℕ} (L R : Arm D r) (w : Perm D) (a b : ℕ) :
    CDF (biword L R w) a b = rank w (R.cut b) (L.cut a) := by
  unfold CDF biword rank
  rw [List.countP_map]
  rw [←Fin.sum_ofFn]
  have count (u : List (Fin D)) : u.countP (fun i=>decide (L.block ((w i).val+1)≤a ∧ R.block (i.val+1)≤b)) =
      (u.map (fun i=>if i.val<R.cut b ∧ (w i).val<L.cut a then 1 else 0)).sum := by
    induction u with
    | nil => rfl
    | cons i is ih =>
      rw [List.countP_cons,List.map_cons,List.sum_cons,ih]
      have cmp : (L.block ((w i).val+1)≤a ∧ R.block (i.val+1)≤b) ↔
          i.val<R.cut b ∧ (w i).val<L.cut a := by rw [L.initial,R.initial,and_comm]
      rw [show (decide (L.block ((w i).val+1)≤a ∧ R.block (i.val+1)≤b)) =
          decide (i.val<R.cut b ∧ (w i).val<L.cut a) by simp only [cmp]]
      split_ifs <;> simp_all
      omega
  simpa [Function.comp_def,List.finRange,List.map_ofFn] using count (List.finRange D)

def ordered (a b : ℕ×ℕ) := a.2<b.2 ∨ (a.2=b.2 ∧ b.1≤a.1)

theorem biword_sorted {D r : ℕ} (L R : Arm D r) (w : Perm D) (max : Maximal R.cuts L.cuts w) :
    (biword L R w).Pairwise ordered := by
  apply List.pairwise_iff_getElem.mpr
  intro a b ha hb lt
  simp only [biword,List.length_map,List.length_finRange] at ha hb
  let i : Fin D:=⟨a,ha⟩
  let j : Fin D:=⟨b,hb⟩
  have h : i<j:=lt
  have increasing := R.monotone (show i.val+1≤j.val+1 by omega)
  have out : ordered (L.block ((w i).val+1),R.block (i.val+1)) (L.block ((w j).val+1),R.block (j.val+1)) := by
    rcases lt_or_eq_of_le increasing with l|e
    · exact Or.inl l
    · exact Or.inr ⟨e,L.monotone (Nat.succ_le_succ (show (w j).val≤(w i).val from (descending w max i j h (R.same i j e)).le))⟩
  simpa [biword,i,j] using out

end MuThree.Application.FlagKwonCoordinates
