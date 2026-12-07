import Applications.ColoringDimensions
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.Data.Matrix.Rank

/-! Traces on the fixed exterior of §5A. The two maps act between the
colorings before and after reducing one disk. Only the one-disk
retraction and moving a disjoint foam past that cup enter the recursion. -/
noncomputable section
namespace MuThree.Application.Packing
open Honeycomb.Patches Colors
variable {I K : Type} [DecidableEq I] [Field K]
abbrev States (U : Finset I) := U → LocalColoring
abbrev Mat (U V : Finset I) (K : Type) := Matrix (States U) (States V) K

structure Cups (I K : Type) [DecidableEq I] [Field K] where
  cap (U : Finset I) (a : I) : Mat (U.erase a) U K
  cup (U : Finset I) (a : I) : Mat U (U.erase a) K
  retract (U : Finset I) (a : I) (h : a∈U) : cap U a * cup U a=1
  disjoint (U : Finset I) (a b : I) (ha : a∈U) (hb : b∈U) (hne : a≠b) :
    (cup U b * cap U b) * cup U a = cup U a * (cup (U.erase a) b * cap (U.erase a) b)

variable (C : Cups I K)

def proj (U : Finset I) (a : I) : Mat U U K := C.cup U a*C.cap U a
def side (U : Finset I) (p : I×Bool) : Mat U U K := if p.2 then proj C U p.1 else 1-proj C U p.1
def sector (U : Finset I) (xs : List (I×Bool)) : Mat U U K := (xs.map (side C U)).prod

private theorem slide (U : Finset I) (a : I) (ha : a∈U) (xs : List (I×Bool))
    (outside : ∀p∈xs, p.1∈U ∧ a≠p.1) :
    sector C U xs * C.cup U a=C.cup U a * sector C (U.erase a) xs := by
  induction xs with
  | nil => simp [sector]
  | cons p ps ih =>
    obtain ⟨inU,ne⟩ := outside p (by simp)
    have tail := ih (fun z hz => outside _ (by simp [hz]))
    have single : side C U p*C.cup U a=C.cup U a*side C (U.erase a) p := by
      cases hb : p.2 <;> simp [side,hb,proj,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,C.disjoint U a p.1 ha inU ne]
    change (side C U p * sector C U ps)*_=_*(side C (U.erase a) p*sector C (U.erase a) ps)
    rw [Matrix.mul_assoc,tail,←Matrix.mul_assoc,single,Matrix.mul_assoc]

private theorem reduce_trace (U : Finset I) (a : I) (ha : a∈U) (xs : List (I×Bool))
    (outside : ∀p∈xs, p.1∈U ∧ a≠p.1) :
    Matrix.trace (proj C U a * sector C U xs) = Matrix.trace (sector C (U.erase a) xs) := by
  unfold proj
  rw [Matrix.mul_assoc,Matrix.trace_mul_comm,Matrix.mul_assoc,slide C U a ha xs outside,
    ←Matrix.mul_assoc,C.retract _ _ ha,Matrix.one_mul]

theorem sector_trace (U : Finset I) (xs : List (I×Bool)) (distinct : (xs.map Prod.fst).Nodup)
    (included : ∀p∈xs,p.1∈U) :
    Matrix.trace (sector C U xs)=(21:K)^(U.card-xs.length)*20^(xs.countP (fun p => !p.2)) := by
  induction xs generalizing U with
  | nil => simp [sector,States,Colors.local_card]
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    have ha := included (a,b) (by simp)
    have nd : a∉ps.map Prod.fst ∧ (ps.map Prod.fst).Nodup := by simpa using distinct
    have out (p : I×Bool) (hp : p∈ps) : p.1∈U ∧ a≠p.1 := by
      refine ⟨included p (by simp [hp]),fun eqn => nd.1 ?_⟩
      exact List.mem_map.mpr ⟨p,hp,eqn.symm⟩
    have rest := ih U nd.2 (fun p hp => (out p hp).1)
    have small := ih (U.erase a) nd.2 (fun p hp => Finset.mem_erase.mpr ⟨(out p hp).2.symm,(out p hp).1⟩)
    have set_le : (ps.map Prod.fst).toFinset ⊆ U.erase a := by
      intro i hi
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
      exact Finset.mem_erase.mpr ⟨(out p hp).2.symm,(out p hp).1⟩
    have le := Finset.card_le_card set_le
    rw [List.toFinset_card_of_nodup nd.2,List.length_map,Finset.card_erase_of_mem ha] at le
    have pos := Finset.card_pos.mpr ⟨a,ha⟩
    have reduce := reduce_trace C U a ha ps out
    rw [small,Finset.card_erase_of_mem ha] at reduce
    have master : U.card-ps.length=U.card-(ps.length+1)+1 := by omega
    have smaller : U.card-1-ps.length=U.card-(ps.length+1) := by omega
    rw [smaller] at reduce
    cases b
    · change Matrix.trace ((1-proj C U a)*sector C U ps)=_
      rw [sub_mul,one_mul,Matrix.trace_sub,rest,reduce,master,pow_succ]
      simp only [List.length_cons,List.countP_cons,Bool.not_false,if_true]
      rw [pow_succ]
      ring
    · change Matrix.trace (proj C U a*sector C U ps)=_
      simpa using reduce

theorem sector_nonzero [CharZero K] (U : Finset I) (xs : List (I×Bool))
    (distinct : (xs.map Prod.fst).Nodup) (included : ∀p∈xs,p.1∈U) : sector C U xs≠0 := by
  intro h
  have ht := sector_trace C U xs distinct included
  rw [h,Matrix.trace_zero] at ht
  have a : (21:K)≠0 := by norm_num
  have b : (20:K)≠0 := by norm_num
  exact (mul_ne_zero (pow_ne_zero _ a) (pow_ne_zero _ b)) ht.symm

/-- The characteristic-zero trace calculation gives the ordinary natural-number
rank of the image whenever the sector acts as a projection. -/
theorem sector_rank [CharZero K] (U : Finset I) (xs : List (I×Bool))
    (distinct : (xs.map Prod.fst).Nodup) (included : ∀p∈xs,p.1∈U)
    (idem : IsIdempotentElem (sector C U xs)) :
    (sector C U xs).rank = 21^(U.card-xs.length)*20^(xs.countP (fun p => !p.2)) := by
  classical
  let m := sector C U xs
  have projection : LinearMap.IsProj (LinearMap.range m.toLin') m.toLin' := by
    constructor
    · exact LinearMap.mem_range_self _
    · rintro _ ⟨v,rfl⟩
      rw [← Matrix.toLin'_mul_apply,show m*m=m from idem]
  have tr := projection.trace
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (States U)),
    LinearMap.toMatrix_eq_toMatrix',LinearMap.toMatrix'_toLin'] at tr
  apply Nat.cast_injective (R := K)
  change (m.rank : K) = _
  rw [show (m.rank : K)=m.trace from tr.symm]
  simpa using sector_trace C U xs distinct included

end MuThree.Application.Packing
