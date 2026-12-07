import Applications.HoneycombSectors
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Subring.Basic

noncomputable section
namespace MuThree.Application.DeformedFlower
open Honeycomb Honeycomb.Patches Packing SmallWebs
open scoped Polynomial

private theorem list_finset_prod {I R : Type} [DecidableEq I] [CommMonoid R] (xs : List I)
    (nd : xs.Nodup) (f : I → R) : (xs.map f).prod=xs.toFinset.prod f := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have na := (List.nodup_cons.mp nd).1
    have tail := ih (List.nodup_cons.mp nd).2
    simp [tail,na]

/-- Orthogonality and completeness in a possibly noncommutative algebra.
The individual circle projectors generate a commutative subring. -/
theorem total_and_orthogonal {K A : Type} [Field K] [Ring A] [Algebra K A] (L : ℕ)
    (F : FoamInterpretation) (H : Composition K F) (G : Exterior (I:=Hex L) F H)
    (S : Gluing F H G Finset.univ A) (two : (2:K)≠0) :
    (∑ f : Hex L → Bool, packed S (mask L f))=1 ∧
    Pairwise (fun f g : Hex L → Bool => packed S (mask L f)*packed S (mask L g)=0) := by
  classical
  let T := Subring.closure (Set.range (projector S))
  letI : CommRing T := Subring.closureCommRingOfComm (s:=Set.range (projector S)) (by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    exact (projector_comm S a b (Finset.mem_univ _) (Finset.mem_univ _)).eq)
  let single (a : Hex L) : T := ⟨projector S a,Subring.subset_closure ⟨a,rfl⟩⟩
  let part (a : Hex L) (bit : Bool) : T := if bit then single a else 1-single a
  have one (a : Hex L) : IsIdempotentElem (single a) := by
    exact Subtype.ext (projector_idem S a (Finset.mem_univ _) two)
  have fromList (f : Hex L → Bool) :
      T.subtype (∏a : Hex L,part a (f a))=packed S (mask L f) := by
    let l := (Finset.univ : Finset (Hex L)).toList
    have save : (l.map (fun a => part a (f a))).prod = ∏a,part a (f a) := by
      simpa [l] using list_finset_prod l Finset.univ.nodup_toList (fun a=>part a (f a))
    rw [←save,map_list_prod]
    unfold packed mask
    rw [List.map_map,List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro a _
    cases bits : f a <;> simp [part,single,factor,bits,Function.comp_def]
  constructor
  · simp_rw [←fromList]
    rw [←map_sum,←Fintype.prod_sum]
    have each (a : Hex L) : ∑ b : Bool, part a b=1 := by simp [Fintype.sum_bool,part]
    simp only [each,Finset.prod_const_one,map_one]
  · intro f g diff
    obtain ⟨i,atI⟩ := Function.ne_iff.mp diff
    have local_zero : part i (f i)*part i (g i)=0 := by
      cases hf : f i <;> cases hg : g i
      all_goals first | exact False.elim (atI (hf.trans hg.symm)) | skip
      · exact (one i).one_sub_mul_self
      · exact (one i).mul_one_sub_self
    rw [←fromList,←fromList,←map_mul,←Finset.prod_mul_distrib,
      Finset.prod_eq_zero (Finset.mem_univ i) local_zero,map_zero]

/-- Evaluate the whole orthogonal family in the ordinary foam algebra.
The fiber comparison is precisely the coordinate description of free
base change along c↦0, uniformly on every endomorphism. -/
theorem ordinary_family {K A B R : Type} [Field K] [CharZero K] [Ring A] [Algebra K A]
    [Algebra K[X] A] [Fintype B] [Ring R] (L : ℕ) (F : FoamInterpretation) (H : Composition K F)
    (G : Exterior (I:=Hex L) F H) (S : Gluing F H G Finset.univ A) (basis : _root_.Basis B K[X] A)
    (reduce : A →+* R) (fiber : ∀z, reduce z=0 → ∀i,(basis.repr z i).coeff 0=0) :
    let Q := fun f : Hex L → Bool => reduce (packed S (mask L f))
    (∀f, IsIdempotentElem (Q f) ∧ Q f≠0) ∧ Pairwise (fun f g => Q f*Q g=0) ∧ ∑f,Q f=1 := by
  dsimp only
  have two : (2:K)≠0 := by norm_num
  have totals := total_and_orthogonal L F H G S two
  refine ⟨?_,?_,?_⟩
  · intro f
    refine ⟨?_,?_⟩
    · change reduce _ * reduce _=reduce _
      rw [←map_mul,(packed_idem S _ (fun _ _ => Finset.mem_univ _) two).eq]
    · intro z
      obtain ⟨i,hi⟩ := (every_ordinary_sector L F H G S basis f).2
      exact hi (fiber _ z i)
  · intro f g diff
    rw [←map_mul,totals.2 diff,map_zero]
  · rw [←map_sum,totals.1,map_one]

end MuThree.Application.DeformedFlower
