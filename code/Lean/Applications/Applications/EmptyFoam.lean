import Applications.CyclotomicFoams
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Span.Basic

/-! The highest-weight object of the ordinary signed foam action. Closed
foams on the empty boundary multiply by disjoint union. Their universal
construction tests against all closed foams, including the empty test.
Slot changes and the graded parameters are kept separate. -/
noncomputable section
namespace MuThree.Application.EmptyFoam
open CyclotomicFoams

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
variable (evaluate : A →ₐ[K] K)

/-- Universal-construction radical on the empty boundary. -/
def radical : Ideal A where
  carrier := {x | ∀y,evaluate (x*y)=0}
  zero_mem' := by simp
  add_mem' := by intro x y a b z;simp [add_mul,a z,b z]
  smul_mem' := by
    intro a x hx y
    change evaluate (a*x*y)=0
    rw [mul_assoc,map_mul,hx,mul_zero]

theorem radical_ker : radical evaluate=RingHom.ker evaluate.toRingHom := by
  ext x
  constructor
  · intro hx
    change ∀y,evaluate (x*y)=0 at hx
    simpa using hx 1
  · intro hx
    change evaluate x=0 at hx
    intro y
    simp [hx]

/-- Specialized closed evaluation identifies the entire endomorphism vector
space on the empty boundary with the coefficient field, in arbitrary
characteristic. No assumption of one-dimensionality is needed. -/
def quotient : A ⧸ radical evaluate ≃+* K := by
  let f := evaluate.toRingHom
  have onto : Function.Surjective f := fun k=>⟨algebraMap K A k,by simp [f]⟩
  exact (Ideal.quotEquivOfEq (radical_ker evaluate)).trans (RingHom.quotientKerEquivOfSurjective onto)

theorem on_base (k : K) :
    quotient evaluate (algebraMap K (A ⧸ radical evaluate) k)=k := by
  change evaluate (algebraMap K A k)=_
  simp

/-- Graded endomorphism spaces at the empty object are the universal
construction on this boundary. Only the scalar-cylinder identification
and disjointness of different homogeneous summands enter. -/
structure Empty (K E : Type) [Field K] [Ring E] [Algebra K E] where
  Raw : Type
  [ring : CommRing Raw]
  [alg : Algebra K Raw]
  eval : Raw →ₐ[K] K
  cylinder : Raw ⧸ radical eval ≃+* E
  constants (k : K) : cylinder (algebraMap K (Raw ⧸ radical eval) k)=algebraMap K E k
  part : ℤ → Submodule K E
  unit_degree : (1:E)∈part 0
  disjoint (d : ℤ) (other : d≠0) : Disjoint (part d) (part 0)

attribute [instance] Empty.ring Empty.alg

variable {E : Type} [Ring E] [Algebra K E] (V : Empty K E)

def scalars : E ≃+* K := V.cylinder.symm.trans (quotient V.eval)

theorem scalar_on (k : K) : scalars V (algebraMap K E k)=k := by
  rw [←V.constants]
  change quotient V.eval (V.cylinder.symm (V.cylinder _))=_
  rw [V.cylinder.symm_apply_apply,on_base]

include V in
theorem scalar_only (z : E) : ∃ k : K,z=algebraMap K E k := by
  refine ⟨scalars V z,(scalars V).injective ?_⟩
  rw [scalar_on]

theorem supported_zero (d : ℤ) (hd : d≠0) (z : E) (hz : z∈V.part d) : z=0 := by
  obtain ⟨k,h⟩:=scalar_only V z
  have base : z∈V.part 0 := by rw [h,Algebra.algebraMap_eq_smul_one];exact (V.part 0).smul_mem k V.unit_degree
  exact (Submodule.disjoint_def.mp (V.disjoint d hd)) z hz base

/-- Rouquier's deformation coordinate z_(i,j) has degree 2j for j>0.
The elementary symmetric functions of dots on a divided-power strand
therefore act by zero on the ordinary highest-weight object. -/
theorem central_parameters {m : ℕ} (highest : Fin m→ℕ) (z : (i : Fin m)→Fin (highest i)→E)
    (deg : ∀i j,z i j∈V.part (2*((j.val:ℤ)+1))) : ∀i j,z i j=0 :=
  fun i j=>supported_zero V _ (by omega) _ (deg i j)

abbrev Slots (m : ℕ) := Fin (m+1) → ℤ

def rectangular (m r : ℕ) : Slots m := fun i=>(rectangle r i.val:ℤ)

def translate {m} (v : Slots m) (j : Fin m) (t : ℤ) : Slots m :=
  fun i=>if i=j.castSucc then v i+t else if i=j.succ then v i-t else v i

def Supported {m} (v : Slots m) : Prop := ∀i,0≤v i ∧ v i≤3

@[simp] theorem left_slot {m} (v : Slots m) (j : Fin m) (t) : translate v j t j.castSucc=v j.castSucc+t := by simp [translate]

@[simp] theorem right_slot {m} (v : Slots m) (j : Fin m) (t) : translate v j t j.succ=v j.succ-t := by
  simp [translate,Fin.ne_of_val_ne (show j.succ.val≠j.castSucc.val by simp)]

theorem dominant {m} (r : ℕ) (j : Fin m) :
    rectangular m r j.castSucc-rectangular m r j.succ=(coefficient r j:ℤ) := by
  simp only [rectangular,rectangle,coefficient,Fin.coe_castSucc,Fin.val_succ]
  split_ifs <;> norm_num <;> omega

theorem killed {m} (r : ℕ) (j : Fin m) : ¬Supported (translate (rectangular m r) j 1) := by
  intro h
  have l:=(h j.castSucc).2
  have u:=(h j.succ).1
  rw [left_slot] at l
  rw [right_slot] at u
  have impossible:=highest_weight r j.val
  simp only [rectangular,Fin.val_succ,Fin.coe_castSucc] at l u
  exact impossible (by unfold mayRaise;omega)

/-- Four consecutive moves in either fixed simple root direction leave the
supported slot set. These bounds prove local nilpotence uniformly at every
weight reached in the 2-action. -/
theorem integrable {m} (v : Slots m) (hv : Supported v) (j : Fin m) :
    ¬Supported (translate v j 4) ∧ ¬Supported (translate v j (-4)) := by
  constructor
  · intro h;have a:=(hv j.castSucc).1;have b:=(h j.castSucc).2;rw [left_slot] at b;omega
  · intro h;have a:=(hv j.castSucc).2;have b:=(h j.castSucc).1;rw [left_slot] at b;omega

end MuThree.Application.EmptyFoam
