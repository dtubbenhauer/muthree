import Applications.LocalCokernel
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.Tactic

/-! Section 4F.2. The middle costalk-to-stalk map is a natural
transformation. Its cokernel preserves a specified summand of a
Bott--Samelson complex. Right exactness identifies the cokernel after
base change with the scalar extension of the integral cokernel. -/
noncomputable section
namespace MuThree.Application.SchubertLocal
open CategoryTheory Primary
open scoped TensorProduct

abbrev Coker {R A B : Type} [Ring R] [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] (f : A →ₗ[R] B) := B ⧸ LinearMap.range f

def transport {R S A B X Y : Type} [Ring R] [Ring S] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup X] [AddCommGroup Y] [Module R A] [Module R B] [Module S X] [Module S Y]
    {f : A →ₗ[R] B} {g : X →ₗ[S] Y}
    (dom : A ≃+ X) (cod : B ≃+ Y) (sq : ∀a, cod (f a)=g (dom a)) : Coker f ≃+ Coker g :=
  QuotientAddGroup.congr (LinearMap.range f).toAddSubgroup (LinearMap.range g).toAddSubgroup cod (by
    ext y
    constructor
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨dom a,(sq a).symm⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨a,rfl⟩ := dom.surjective x
      exact ⟨f a,⟨a,rfl⟩,sq a⟩)

def extendCoker {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →ₗ[ℤ] B)
    (P : Type) [AddCommGroup P] :
    Coker (f.lTensor P) ≃+ P ⊗[ℤ] Coker f :=
  (lTensor.equiv P (LinearMap.exact_iff.mpr (Submodule.ker_mkQ _)) (Submodule.mkQ_surjective _)).toAddEquiv

section Naturality
variable {R C : Type} [Ring R] [Category.{0} C]
    {costalk stalk : C ⥤ ModuleCat.{0} R} (m : costalk ⟶ stalk)

private def onCoker {E B : C} (a : E ⟶ B) : Coker (m.app E).hom →ₗ[R] Coker (m.app B).hom :=
  (LinearMap.range (m.app E).hom).mapQ (LinearMap.range (m.app B).hom) (stalk.map a).hom (by
    rintro _ ⟨x,rfl⟩
    exact ⟨(costalk.map a).hom x,congrArg (fun h : costalk.obj E ⟶ stalk.obj B => h.hom x) (m.naturality a)⟩)

/-- An actual split inclusion of parity objects yields an actual cyclic factor
in the local form of the larger object. The functoriality is proved on classes
in the cokernel rather than assumed for this particular form. -/
def onSummand {E B : C} (i : E ⟶ B) (p : B ⟶ E) (retract : i ≫ p=𝟙 E) :
    Summand (Coker (m.app E).hom) (Coker (m.app B).hom) := by
  refine ⟨(onCoker m i).toAddMonoidHom,(onCoker m p).toAddMonoidHom,?_⟩
  intro x
  obtain ⟨b,rfl⟩ := (LinearMap.range (m.app E).hom).mkQ_surjective x
  change Submodule.Quotient.mk ((stalk.map p).hom ((stalk.map i).hom b))=Submodule.Quotient.mk b
  have h := congrArg (fun z : E ⟶ E => (stalk.map z).hom b) retract
  exact congrArg (Submodule.Quotient.mk (p:=LinearMap.range (m.app E).hom))
    (show (stalk.map p).hom ((stalk.map i).hom b) = b by simpa using h)
end Naturality

def nested {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : Summand A B) (g : Summand B C) : Summand A C :=
  ⟨g.includeMap.comp f.includeMap,f.projectMap.comp g.projectMap,by intro x; simp [g.retract,f.retract]⟩
def changeTarget {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : Summand A B) (e : B ≃+ C) : Summand A C :=
  ⟨e.toAddMonoidHom.comp f.includeMap, f.projectMap.comp e.symm.toAddMonoidHom,by intro x; simp [f.retract]⟩

/-- A word in the adjacent simple transpositions of the actual symmetric group. -/
abbrev Letter (D : ℕ) := {s : Fin D × Fin D // s.1.val+1=s.2.val}
abbrev Word (D : ℕ) := List (Letter D)
def permutation {D : ℕ} (w : Word D) : Equiv.Perm (Fin D) :=
  (w.map fun s => Equiv.swap s.val.1 s.val.2).prod
def Reduced {D : ℕ} (w : Equiv.Perm (Fin D)) (q : Word D) : Prop :=
  permutation q=w ∧ ∀ t : Word D, permutation t=w → q.length≤t.length


def middle {D : ℕ} (x : Equiv.Perm (Fin D)) : ℤ :=
  -(((Finset.univ.filter fun ij : Fin D × Fin D => ij.1 < ij.2 ∧ x ij.2 < x ij.1).card:ℕ):ℤ)

/-- The costalk and stalk of the integral Bott--Samelson complex at any cell
and cohomological degree, and the canonical map between them. -/
structure Integral (D : ℕ) where
  costalk : Equiv.Perm (Fin D) → Word D → ℤ → AddCommGrp.{0}
  stalk : Equiv.Perm (Fin D) → Word D → ℤ → AddCommGrp.{0}
  naturalMap (x : Equiv.Perm (Fin D)) (q : Word D) (a : ℤ) : (costalk x q a) →+ (stalk x q a)

/-- The last three fields are the general Bott--Samelson summand of JMW,
proof of Theorem 4.6 using Proposition 4.11: parity and isomorphism on the
open cell identify the unique unshifted pointwise rank-one top summand.
These fields are independent of the chosen lower cell and of all local forms. -/
structure Fibres (D p : ℕ) [Fact p.Prime] (C : Type) [Category.{0} C] where
  parity : Equiv.Perm (Fin D) → C
  bott : Word D → C
  costalk : Equiv.Perm (Fin D) → ℤ → C ⥤ ModuleCat.{0} ℤ_[p]
  stalk : Equiv.Perm (Fin D) → ℤ → C ⥤ ModuleCat.{0} ℤ_[p]
  naturalMap (x : Equiv.Perm (Fin D)) (a : ℤ) : costalk x a ⟶ stalk x a
  incl (w : Equiv.Perm (Fin D)) (q : Word D) (hr : Reduced w q) : parity w ⟶ bott q
  proj (w : Equiv.Perm (Fin D)) (q : Word D) (hr : Reduced w q) : bott q ⟶ parity w
  splits (w : Equiv.Perm (Fin D)) (q : Word D) (hr : Reduced w q) : incl w q hr ≫ proj w q hr=𝟙 _

/-- Flat coefficient change on the two actual cohomology groups and its
naturality with respect to the local map. No cokernel assertion is an input. -/
structure CoefficientChange {D p : ℕ} [Fact p.Prime] {C : Type} [Category.{0} C]
    (I : Integral D) (B : Fibres D p C) where
  costalk (x q a) : (ℤ_[p] ⊗[ℤ] (I.costalk x q a)) ≃+ (B.costalk x a).obj (B.bott q)
  stalk (x q a) : (ℤ_[p] ⊗[ℤ] (I.stalk x q a)) ≃+ (B.stalk x a).obj (B.bott q)
  naturality (x q a) (u) : stalk x q a (((I.naturalMap x q a).toIntLinearMap.lTensor ℤ_[p]) u) =
    ((B.naturalMap x a).app (B.bott q)).hom (costalk x q a u)

/-- The middle form in bases for the *parity extension* of w, as in
Lemma 4F.1. It has no reduced-word parameter. -/
structure ParityMatrix {D p : ℕ} [Fact p.Prime] {C : Type} [Category.{0} C]
    (B : Fibres D p C) (x w : Equiv.Perm (Fin D)) (n : ℕ) where
  rows : ℕ
  cols : ℕ
  M : Matrix (Fin rows) (Fin cols) ℤ_[p]
  source : ((Fin cols) → ℤ_[p]) ≃ₗ[ℤ_[p]] (B.costalk x (middle x)).obj (B.parity w)
  target : ((Fin rows) → ℤ_[p]) ≃ₗ[ℤ_[p]] (B.stalk x (middle x)).obj (B.parity w)
  actual (u) : target (M.mulVec u) = ((B.naturalMap x (middle x)).app (B.parity w)).hom (source u)
  rankOne : (M.map (algebraMap ℤ_[p] ℚ_[p])).rank=1
  scalarIdeal : LocalForm.scalarIdeal M = Ideal.span {(n:ℤ_[p])}

theorem primePowerIdeal (n p : ℕ) (hn : n ≠ 0) [hp : Fact p.Prime] :
    Ideal.span {(n:ℤ_[p])} = Ideal.span {(p:ℤ_[p])^n.factorization p} := by
  have hn' : (n:ℤ_[p])≠0 := Nat.cast_ne_zero.mpr hn
  have val : (n:ℤ_[p]).valuation=n.factorization p := by
    rw [Nat.factorization_def _ hp.out]
    have eqn : ((n:ℤ_[p]).valuation:ℤ) = (padicValNat p n:ℤ) := by
      rw [←PadicInt.valuation_coe,PadicInt.coe_natCast,Padic.valuation_natCast]
    exact_mod_cast eqn
  apply Ideal.span_singleton_eq_span_singleton.mpr
  refine ⟨(PadicInt.unitCoeff hn')⁻¹,?_⟩
  nth_rewrite 1 [PadicInt.unitCoeff_spec hn']
  rw [val]
  simp [mul_comm,mul_left_comm]

abbrev Prime := {p : ℕ // p.Prime}
local instance (p : Prime) : Fact p.val.Prime := ⟨p.property⟩

/-- Lemma 4F.2, relative to the middle form of Lemma 4F.1, the general
Bott--Samelson parity summand, and flat change on local cochains. The two
labels and the integral form are fixed before the prime or the reduced word
is chosen. -/
theorem every_reduced_word {D n : ℕ} (hn : n≠0) (I : Integral D)
    (C : Prime → Type) [∀ p, Category.{0} (C p)] (B : ∀ p, Fibres D p.val (C p))
    (change : ∀ p, CoefficientChange I (B p)) (x w : Equiv.Perm (Fin D))
    (parityForm : ∀ p : Prime, p.val∣n → ParityMatrix (B p) x w n)
    (q : Word D) (hr : Reduced w q) :
    ∃ H : AddSubgroup (Coker (I.naturalMap x q (middle x)).toIntLinearMap),
      Nonempty (Coker (I.naturalMap x q (middle x)).toIntLinearMap ≃+ ZMod n × H) := by
  apply direct_factor n hn
  intro p hp
  let t : Prime := ⟨p,Nat.prime_of_mem_primeFactors hp⟩
  letI : Fact p.Prime := ⟨t.property⟩
  let A := parityForm t (Nat.dvd_of_mem_primeFactors hp)
  let s := Classical.choice (LocalForm.padic_cokernel p (n.factorization p) A.M A.rankOne
    (A.scalarIdeal.trans (primePowerIdeal n p hn)))
  let e := transport (f:=A.M.mulVecLin) (g:=(((B t).naturalMap x (middle x)).app ((B t).parity w)).hom) A.source.toAddEquiv A.target.toAddEquiv A.actual
  let f := onSummand ((B t).naturalMap x (middle x)) ((B t).incl w q hr) ((B t).proj w q hr) ((B t).splits w q hr)
  let b := change t
  let ext := transport (f:=(I.naturalMap x q (middle x)).toIntLinearMap.lTensor ℤ_[p])
    (g:=(((B t).naturalMap x (middle x)).app ((B t).bott q)).hom) (b.costalk x q (middle x)) (b.stalk x q (middle x)) (b.naturality x q (middle x))
  let c := ext.symm.trans (extendCoker (I.naturalMap x q (middle x)).toIntLinearMap ℤ_[p])
  exact LocalForm.descend_primary p (n.factorization p) (changeTarget (nested (changeTarget s e) f) c)

end MuThree.Application.SchubertLocal
