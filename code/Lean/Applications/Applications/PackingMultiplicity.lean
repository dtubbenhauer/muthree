import Applications.Disk
import MuThree.HoneycombGrowth
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Ring.Idempotent
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Tactic

/-! The Krull–Schmidt and grading steps following Lemma 5A.1. Orthogonal
summands have additive multisets of shifted indecomposable factors. The
argument uses only these general facts about decompositions; the lower
bound and the shift/label pigeonhole estimate are proved. -/
noncomputable section
namespace MuThree.Application.Multiplicity
open CategoryTheory

variable {R Label : Type} [Ring R]

structure Decomposition (R Label : Type) [Ring R] where
  factors : R → Multiset (Label × ℤ)
  empty : factors 0=0
  detects {e : R} : IsIdempotentElem e → e≠0 → 0<(factors e).card
  split {e f : R} : IsIdempotentElem e → IsIdempotentElem f → e*f=0 → f*e=0 →
    factors (e+f)=factors e+factors f

def orth (a b : R) := a*b=0 ∧ b*a=0

private theorem orth_sum (a : R) (xs : List R) (h : ∀x∈xs,orth a x) : orth a xs.sum := by
  induction xs with
  | nil => simp [orth]
  | cons x xs ih =>
    have head := h x (by simp)
    have tail := ih (fun z hz => h z (by simp [hz]))
    simp [orth,List.sum_cons,mul_add,add_mul,head.1,head.2,tail.1,tail.2]

theorem many_factors (D : Decomposition R Label) (qs : List R)
    (each : ∀q∈qs,IsIdempotentElem q ∧ q≠0) (disjoint : qs.Pairwise orth) :
    IsIdempotentElem qs.sum ∧ qs.length≤(D.factors qs.sum).card := by
  induction qs with
  | nil => simp [D.empty,IsIdempotentElem]
  | cons q qs ih =>
    have pair := List.pairwise_cons.mp disjoint
    have cross := orth_sum q qs pair.1
    have head := each q (by simp)
    have tail := ih (fun p hp => each p (by simp [hp])) pair.2
    have idem : IsIdempotentElem (q+qs.sum) := by
      change (q+qs.sum)*(q+qs.sum)=_
      simp only [add_mul,mul_add,cross.1,cross.2,head.1.eq,tail.1.eq,add_zero,zero_add]
    refine ⟨idem,?_⟩
    rw [List.sum_cons,D.split head.1 tail.1 cross.1 cross.2,Multiset.card_add,List.length_cons]
    have := D.detects head.1 head.2
    omega

section Grading
variable {C : Type} [Category C] [Preadditive C]
structure Copy (Y W : C) where
  inc : Y ⟶ W
  proj : W ⟶ Y
  retract : inc ≫ proj=𝟙 Y

theorem degree_between {Y W : C} (lo hi : Copy Y W) (nontrivial : 𝟙 Y≠0)
    (d : ℤ) (grade : ∀ {A B : C},(A ⟶ B) → ℤ → Prop)
    (compose : ∀ {A B D:C} (f : A ⟶ B) (g : B ⟶ D) (i j : ℤ),grade f i → grade g j → grade (f ≫ g) (i+j))
    (low : grade lo.proj d) (high : grade hi.inc d) :
    ∃f : W ⟶ W, f≠0 ∧ grade f (2*d) := by
  refine ⟨lo.proj ≫ hi.inc,?_,by simpa [two_mul] using compose _ _ _ _ low high⟩
  intro z
  have cut := congrArg (fun f : W ⟶ W => lo.inc ≫ f ≫ hi.proj) z
  simp only [Category.assoc,hi.retract,Category.comp_id,lo.retract,Limits.zero_comp,Limits.comp_zero] at cut
  exact nontrivial cut
end Grading

private def shiftIndex (B : ℕ) (s : ℤ) (h : s.natAbs≤B) : Fin (2*B+1) :=
  ⟨(s+B).toNat,by omega⟩

/-- Encode a shifted label by its boundary state word and its shift
coordinate. Labels outside the support need not admit such an encoding. -/
theorem support_bound [DecidableEq Label] (w : Multiset (Label×ℤ)) (b B : ℕ)
    (word : Label → Fin b → Fin 3) (inj : Function.Injective word)
    (bound : ∀p∈w,p.2.natAbs≤B) :
    w.toFinset.card≤3^b*(2*B+1) := by
  classical
  let f (p : {p // p∈w.toFinset}) : (Fin b → Fin 3) × Fin (2*B+1) :=
    (word p.val.1,shiftIndex B p.val.2 (bound _ (Multiset.mem_toFinset.mp p.property)))
  have one : Function.Injective f := by
    intro a z h
    have first := inj (congrArg Prod.fst h)
    have second := congrArg (fun p : (Fin b → Fin 3) × Fin (2*B+1) => p.2.val) h
    have ba := bound a.val (Multiset.mem_toFinset.mp a.property)
    have bz := bound z.val (Multiset.mem_toFinset.mp z.property)
    apply Subtype.ext
    apply Prod.ext first
    change (a.val.2+B).toNat=(z.val.2+B).toNat at second
    omega
  have cl := Fintype.card_le_of_injective f one
  change Fintype.card ↥w.toFinset ≤ _ at cl
  rw [Fintype.card_coe] at cl
  simpa using cl

theorem large_coefficient [DecidableEq Label] (D : Decomposition R Label) (L b : ℕ)
    (large : 8192*(65+1)≤L) (boundary : b≤9*(L+1))
    (word : Label → Fin b → Fin 3) (inj : Function.Injective word)
    (bound : ∀p∈D.factors 1,p.2.natAbs≤32*(L+1)^2)
    (qs : List R) (each : ∀q∈qs, IsIdempotentElem q ∧ q≠0) (orthogonal : qs.Pairwise orth)
    (whole : qs.sum=1) (many : 2^Honeycomb.squarePacking L≤qs.length) :
    ∃p∈D.factors 1, 2^(L^2/512)≤(D.factors 1).count p := by
  classical
  let w := D.factors 1
  let labels := w.toFinset.toList
  let m := labels.map (fun p => w.count p)
  have count := (many_factors D qs each orthogonal).2
  rw [whole] at count
  have total : m.sum=w.card := by
    change (w.toFinset.toList.map _).sum=w.card
    rw [Finset.sum_map_toList]
    exact Multiset.toFinset_sum_count_eq w
  have support := support_bound w b (32*(L+1)^2) word inj bound
  have sb : 2*(32*(L+1)^2)+1≤65*(L+1)^2 := by nlinarith [Nat.zero_le L]
  have length : m.length≤65*(L+1)^2*3^(9*(L+1)) := by
    have powb := Nat.pow_le_pow_right (by decide : (0:Nat)<3) boundary
    have endp := Nat.mul_le_mul powb sb
    simpa only [m,labels,List.length_map,Finset.length_toList,Nat.mul_comm (3^_)] using support.trans endp
  have sums : 2^Honeycomb.squarePacking L≤m.sum := by rw [total]; exact many.trans count
  obtain ⟨a,ha,h⟩ := Honeycomb.quadratic_multiplicity L 65 large m sums length
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
  exact ⟨p,by simpa [labels,w] using hp,h⟩

end MuThree.Application.Multiplicity
