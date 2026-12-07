import Applications.FlagMultiplicity
import Applications.FoamWordComparison
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! Inflation in the Brauer comparison in §§4C–4D. The actual ordinary
KLR presentation surjects onto the cyclotomic one, before and after
coefficient change. The graded submodule lattice, simple subquotients
and their integer shifts are preserved. This proves the equality of the
two projective decomposition entries from the general graded Brauer law. -/
noncomputable section
namespace MuThree.Application.FlagInflation
open CategoryTheory CyclotomicFoams FoamWordComparison FlagMultiplicity
open scoped TensorProduct

inductive AmbientRelation {m n : ℕ} (edge : ℕ→Bool) (b : Fin m→ℕ) : Expr m n → Expr m n → Prop
  | relation (x y) (valid : ∀ (R : Type) [Ring R] (g : Gen m n→R),
       KLR edge b g → FreeAlgebra.lift ℤ g x=FreeAlgebra.lift ℤ g y) : AmbientRelation edge b x y

abbrev Dynkin (m n : ℕ) (edge : ℕ→Bool) (b : Fin m→ℕ) := RingQuot (@AmbientRelation m n edge b)

def quotient {m n : ℕ} (edge : ℕ→Bool) (b wt : Fin m→ℕ) : Dynkin m n edge b →+* Source m n edge b wt :=
  RingQuot.lift ⟨RingQuot.mkRingHom _,by
    intro x y h
    rcases h with ⟨valid⟩
    exact RingQuot.mkRingHom_rel (Equation.relations x y (fun R _ g rel _=>valid R g rel))⟩

theorem quotient_onto {m n} (edge) (b wt : Fin m→ℕ) : Function.Surjective (quotient (n:=n) edge b wt) := by
  intro y
  obtain ⟨q,rfl⟩:=RingQuot.mkRingHom_surjective _ y
  exact ⟨RingQuot.mkRingHom _ q,by simp [quotient]⟩

variable {A B : Type} [Ring A] [Ring B] (q : A→+*B)

def scalarQuotient (k : Type) [CommRing k] : (k ⊗[ℤ] A) →ₐ[ℤ] k ⊗[ℤ] B :=
  Algebra.TensorProduct.map (AlgHom.id ℤ k) q.toIntAlgHom

theorem scalar_onto (k : Type) [CommRing k] (onto : Function.Surjective q) :
    Function.Surjective (scalarQuotient q k) := by
  exact TensorProduct.map_surjective (g:=LinearMap.id (R:=ℤ) (M:=k)) (g':=q.toIntAlgHom.toLinearMap)
    (fun i=>⟨i,rfl⟩) onto

/-- All homogeneous coordinates are retained when restricting scalars. -/
structure GrModule (A : Type) [Ring A] where
  module : ModuleCat.{0} A
  grade : ℤ → module →+ module

def shift (M : GrModule B) (s : ℤ) : GrModule B := {M with grade:=fun d=>M.grade (d-s)}
def inflate (M : GrModule B) : GrModule A where
  module:=(ModuleCat.restrictScalars q).obj M.module
  grade:=M.grade
theorem inflate_shift (M : GrModule B) (s : ℤ) : inflate q (shift M s)=shift (inflate q M) s := rfl

def Homogeneous (M : GrModule B) (N : Submodule B M.module) := ∀x∈N,∀d,M.grade d x∈N

/-- Equality of the entire submodule lattices, including modules not
semisimple, over the residue algebra. -/
def restrict (M : GrModule B) (N : Submodule B M.module) : Submodule A (inflate q M).module where
  carrier := {x | x∈N}
  zero_mem' := N.zero_mem
  add_mem' := N.add_mem
  smul_mem' := fun a=>N.smul_mem (q a)

def liftSub (onto : Function.Surjective q) (M : GrModule B) (N : Submodule A (inflate q M).module) :
    Submodule B M.module where
  carrier := {x : M.module | (x : (inflate q M).module)∈N}
  zero_mem' := N.zero_mem
  add_mem' := N.add_mem
  smul_mem' := by
    intro b x hx
    obtain ⟨a,rfl⟩:=onto b
    exact N.smul_mem a (show (x : (inflate q M).module)∈N from hx)

def submodules (onto : Function.Surjective q) (M : GrModule B) :
    Submodule B M.module ≃o Submodule A (inflate q M).module where
  toFun := restrict q M
  invFun := liftSub q onto M
  left_inv _:=rfl
  right_inv _:=rfl
  map_rel_iff':=Iff.rfl

theorem homogeneous_iff (onto : Function.Surjective q) (M : GrModule B) (N : Submodule B M.module) :
    Homogeneous (inflate q M) (submodules q onto M N) ↔ Homogeneous M N := Iff.rfl

def Simple (M : GrModule B) : Prop := Nontrivial M.module ∧
  ∀N : Submodule B M.module,Homogeneous M N → N=⊥ ∨ N=⊤

theorem simple_inflates (onto : Function.Surjective q) {M : GrModule B} (h : Simple M) : Simple (inflate q M) := by
  refine ⟨h.1,?_⟩
  intro N hn
  let e:=submodules q onto M
  obtain ⟨V,rfl⟩:=e.surjective N
  rcases h.2 V hn with h|h
  · exact Or.inl (by rw [h];exact e.map_bot)
  · exact Or.inr (by rw [h];exact e.map_top)

/-- A filtration by actual graded submodules, with a graded surjection
from each next term to the specified simple shift and the previous term
as its kernel. -/
structure Series {I : Type} (M : GrModule B) (simples : I→GrModule B) where
  n : ℕ
  level : Fin (n+1) → Submodule B M.module
  homogeneous (i) : Homogeneous M (level i)
  first : level 0=⊥
  last : level (Fin.last n)=⊤
  label : Fin n→ I
  degree : Fin n→ ℤ
  simple (t) : Simple (shift (simples (label t)) (degree t))
  next (t : Fin n) : level t.succ →ₗ[B] (shift (simples (label t)) (degree t)).module
  surj (t) : Function.Surjective (next t)
  kernel (t : Fin n) (x : M.module) : x∈level t.castSucc ↔ ∃ v : level t.succ,v.val=x ∧ next t v=0
  graded (t) (d : ℤ) (v : level t.succ) :
    next t ⟨M.grade d v.val,homogeneous _ _ v.property d⟩=(shift (simples (label t)) (degree t)).grade d (next t v)

def inflateSeries {I : Type} (onto : Function.Surjective q) {M : GrModule B} {s : I→GrModule B} (F : Series M s) :
    Series (inflate q M) (fun i=>inflate q (s i)) where
  n:=F.n
  level i:=submodules q onto M (F.level i)
  homogeneous i:=F.homogeneous i
  first:=by rw [F.first];exact (submodules q onto M).map_bot
  last:=by rw [F.last];exact (submodules q onto M).map_top
  label:=F.label
  degree:=F.degree
  simple t:=simple_inflates q onto (F.simple t)
  next t:={toFun:=F.next t, map_add':=(F.next t).map_add,
           map_smul':=fun a v=>(F.next t).map_smul (q a) v}
  surj t:=F.surj t
  kernel t:=F.kernel t
  graded t:=F.graded t

def count {I : Type} [DecidableEq I] {M : GrModule B} {s : I→GrModule B}
    (F : Series M s) (i : I) (d : ℤ) : ℕ :=
  (Finset.univ.filter (fun t=>F.label t=i ∧ F.degree t=d)).card

theorem count_inflated {I : Type} [DecidableEq I] (onto : Function.Surjective q)
    {M : GrModule B} {s : I→GrModule B} (F : Series M s) (i : I) (d : ℤ) :
    count (inflateSeries q onto F) i d=count F i d := rfl

/-- Brauer reciprocity for two named modular systems on a stable lattice.
M is the reduction of the chosen generic-simple lattice. The two instances
read the projective coefficient by counting that modular simple shift
in *any* composition series of the respective reduction. The Dynkin
labels below are restricted to the inflations of the surviving simples;
they need not exhaust the ambient Dynkin labels. -/
theorem projective_coefficient {I : Type} [DecidableEq I] (onto : Function.Surjective q)
    (M : GrModule B) (s : I→GrModule B) (F : Series M s) (w : I)
    (cyclotomic dynkin : Laurent)
    (brauerC : ∀ T : Series M s,∀d,cyclotomic d=count T w d)
    (brauerD : ∀ T : Series (inflate q M) (fun i=>inflate q (s i)),∀d,dynkin d=count T w d) :
    cyclotomic=dynkin := by
  ext d
  exact (brauerC F d).trans ((count_inflated q onto F w d).symm.trans (brauerD (inflateSeries q onto F) d).symm)

end MuThree.Application.FlagInflation
