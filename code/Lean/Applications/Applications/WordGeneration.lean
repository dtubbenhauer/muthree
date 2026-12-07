import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Tactic

/-! Integral passage from word projectives in §4C, p. 20, lines
1443–1450. A proper subgroup of a finitely generated abelian group
has a simple cyclic quotient. Multiplication by its characteristic
vanishes, contradicting generation on that residue fibre. -/
noncomputable section
namespace MuThree.Application.WordGeneration

theorem span_from_fibres {A : Type} [AddCommGroup A] [Module.Finite ℤ A]
    (I : Submodule ℤ A)
    (allFibres : ∀ p : ℕ, p.Prime → ∀ x : A, ∃ y : A, x-(p:ℤ)•y∈I) : I=⊤ := by
  by_contra proper
  obtain ⟨B,coat,incl⟩ := (eq_top_or_exists_le_coatom I).resolve_left proper
  let S := A ⧸ B
  letI : Module ℤ S := Submodule.Quotient.module B
  letI : IsSimpleModule ℤ S := isSimpleModule_iff_isCoatom.mpr coat
  letI : Nontrivial S := IsSimpleModule.nontrivial ℤ S
  obtain ⟨v,nonzero⟩ := exists_ne (0:S)
  let J : Ideal ℤ := LinearMap.ker (LinearMap.toSpanSingleton ℤ S v)
  letI : J.IsMaximal := IsSimpleModule.ker_toSpanSingleton_isMaximal ℤ nonzero
  let g := Submodule.IsPrincipal.generator J
  have prime : Prime g := Submodule.IsPrincipal.prime_generator_of_isPrime J
    (Ring.ne_bot_of_isMaximal_of_not_isField inferInstance Int.not_isField)
  have gv : g • v=0 := Submodule.IsPrincipal.generator_mem J
  have kill (z : S) : (g.natAbs:ℤ) • z=0 := by
    obtain ⟨k,eqn⟩ := IsSimpleModule.toSpanSingleton_surjective ℤ nonzero z
    change k • v=z at eqn
    rw [←eqn,smul_comm,Int.natCast_natAbs]
    rcases le_total 0 g with nonneg|nonpos
    · simp only [abs_of_nonneg nonneg,gv,smul_zero]
    · simp only [abs_of_nonpos nonpos,neg_smul,gv,neg_zero,smul_zero]
  obtain ⟨x,eqn⟩ := B.mkQ_surjective v
  obtain ⟨y,mem⟩ := allFibres g.natAbs (Int.prime_iff_natAbs_prime.mp prime) x
  have nil : B.mkQ (x-(g.natAbs:ℤ) • y)=0 := (Submodule.Quotient.mk_eq_zero B).mpr (incl mem)
  rw [map_sub,B.mkQ.map_smul,kill,sub_zero,eqn] at nil
  exact nonzero nil

/-- I consists of sums of maps factoring through shifts of the chosen
word object. Closure under right composition lets one test only the
identity on each fibre. -/
theorem identity_factors {A : Type} [Ring A] [Module.Finite ℤ A] (I : Submodule ℤ A)
    (compose : ∀ e∈I, ∀ x : A, e*x∈I)
    (identityOnFibres : ∀ p : ℕ, p.Prime → ∃ a : A, 1-(p:ℤ)•a∈I) :
    (1:A)∈I := by
  have full := span_from_fibres I (fun p hp x => by
    obtain ⟨a,h⟩ := identityOnFibres p hp
    exact ⟨a*x,by simpa [sub_mul,mul_assoc] using compose _ h x⟩)
  rw [full]
  exact Submodule.mem_top

open CategoryTheory

section
variable {C : Type} [Category.{0} C] [Preadditive C] {ι : Type} (X : C) (words : ι → C)

/-- The family can contain all finite sums of grading shifts of the word projective. -/
def through : Set (End X) := {e | ∃ i, ∃ u : X ⟶ words i, ∃ v : words i ⟶ X, u ≫ v = e}

private theorem compose_through (e : End X) (h : e ∈ Submodule.span ℤ (through X words))
    (x : End X) : e*x ∈ Submodule.span ℤ (through X words) := by
  induction h using Submodule.span_induction with
  | mem e h =>
    obtain ⟨i,u,v,rfl⟩ := h
    exact Submodule.subset_span ⟨i,x ≫ u,v,by simp [End.mul_def]⟩
  | zero => simp
  | add a b ha hb ia ib => simpa only [add_mul] using Submodule.add_mem _ ia ib
  | smul c a ha ia => simpa only [smul_mul_assoc] using Submodule.smul_mem _ c ia

/-- Hom base change lifts both legs of a splitting. Here the kernel of
reduction on degree-zero endomorphisms is precisely the multiples of p. -/
theorem lift_fibre_split {D : Type} [Category.{0} D] [Preadditive D] (p : ℕ) (F : C ⥤ D)
    [F.Additive]
    (out : ∀ i, Function.Surjective (F.map : (X ⟶ words i) → _))
    (back : ∀ i, Function.Surjective (F.map : (words i ⟶ X) → _))
    (kernel : ∀ e : End X, F.map e = 0 → ∃ a : End X, e = (p:ℤ) • a)
    (split : ∃ i, ∃ u : F.obj X ⟶ F.obj (words i), ∃ v : F.obj (words i) ⟶ F.obj X,
      u ≫ v = 𝟙 _) :
    ∃ a : End X, 1-(p:ℤ)•a ∈ Submodule.span ℤ (through X words) := by
  obtain ⟨i,u,v,uv⟩ := split
  obtain ⟨s,hs⟩ := out i u
  obtain ⟨t,ht⟩ := back i v
  have zero : F.map (𝟙 X - s ≫ t) = 0 := by simp [hs,ht,uv]
  obtain ⟨a,ha⟩ := kernel _ zero
  refine ⟨a,?_⟩
  rw [←ha,End.one_def,sub_sub_cancel]
  exact Submodule.subset_span ⟨i,s,t,rfl⟩

private theorem finite_composites {e : End X} (he : e ∈ Submodule.span ℤ (through X words)) :
    ∃ terms : List (End X), terms.sum = e ∧ ∀ b ∈ terms, b ∈ through X words := by
  induction he using Submodule.span_induction with
  | mem e h => exact ⟨[e],by simp,by simpa using h⟩
  | zero => exact ⟨[],rfl,by simp⟩
  | add a b ha hb ia ib =>
    obtain ⟨u,rfl,hu⟩ := ia
    obtain ⟨v,rfl,hv⟩ := ib
    refine ⟨u++v,List.sum_append,?_⟩
    intro b hb
    exact (List.mem_append.mp hb).elim (hu b) (hv b)
  | smul c a ha ia =>
    obtain ⟨u,rfl,hu⟩ := ia
    refine ⟨u.map (c • ·),List.smul_sum.symm,?_⟩
    intro b hb
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hb
    obtain ⟨i,s,t,rfl⟩ := hu f hf
    exact ⟨i,c • s,t,Preadditive.zsmul_comp s t c⟩

/-- The integral identity is a finite sum of actual composites through the chosen
objects. The integral Hom groups can therefore be used to split an integral web.
For each prime the special fibre supplies a word summand and Hom base change. -/
theorem word_generation [Module.Finite ℤ (End X)] (D : ℕ → Type) [∀ p, Category.{0} (D p)]
    [∀ p, Preadditive (D p)] (F : ∀ p, C ⥤ D p) [∀ p, (F p).Additive]
    (out : ∀ p : ℕ, p.Prime → ∀ i, Function.Surjective ((F p).map : (X ⟶ words i) → _))
    (back : ∀ p : ℕ, p.Prime → ∀ i, Function.Surjective ((F p).map : (words i ⟶ X) → _))
    (kernel : ∀ p : ℕ, p.Prime → ∀ e : End X, (F p).map e = 0 → ∃ a : End X, e = (p:ℤ) • a)
    (split : ∀ p : ℕ, p.Prime → ∃ i, ∃ u : (F p).obj X ⟶ (F p).obj (words i),
      ∃ v : (F p).obj (words i) ⟶ (F p).obj X, u ≫ v = 𝟙 _) :
    ∃ terms : List (End X), terms.sum = 𝟙 X ∧ ∀ e ∈ terms, e ∈ through X words := by
  have idMem := identity_factors _ (compose_through X words) (fun p hp =>
    lift_fibre_split X words p (F p) (out p hp) (back p hp) (kernel p hp) (split p hp))
  exact finite_composites X words idMem
end

/-- An ordinary lowering word has a finite elementary web decomposition.
Tubbenhauer's divided-word monomial, expanded and evaluated at q=1,
has coefficient the product of the ordinary factorials. Independence of
the web basis detects the occurrence of the required web; its *graded*
inclusion and projection come from the elementary foam splittings. -/
theorem word_summand {C B A : Type} [Category.{0} C] [AddCommGroup A] (basis : Basis B ℤ A)
    (W : B) (ordinaryWord : C) (graded : ℤ → B → C)
    {L : Type} [Fintype L] (label : L → B) (shift : L → ℤ)
    (incl : ∀ t, graded (shift t) (label t) ⟶ ordinaryWord)
    (proj : ∀ t, ordinaryWord ⟶ graded (shift t) (label t))
    (split : ∀ t, incl t ≫ proj t = 𝟙 _)
    (powers : List ℕ) (character : ∑ t, basis (label t) =
      (((powers.map Nat.factorial).prod:ℕ):ℤ) • basis W) :
    (∀ t, label t=W) ∧ ∃ degree : ℤ, ∃ i : graded degree W ⟶ ordinaryWord,
      ∃ p : ordinaryWord ⟶ graded degree W, i ≫ p = 𝟙 _ := by
  classical
  let m := (powers.map Nat.factorial).prod
  have positive : 0<m := by
    apply List.prod_pos
    intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    exact Nat.factorial_pos b
  have count (w : B) : ((Finset.univ.filter fun t => label t=w).card:ℤ) =
      (if W=w then (m:ℤ) else 0) := by
    have eqn := congrArg (fun x : A => basis.repr x w) character
    by_cases same : W=w <;>
      simpa [m,Finsupp.finset_sum_apply,Finsupp.smul_apply,Finsupp.single_apply,Finset.sum_boole,same] using eqn
  have only (t : L) : label t=W := by
    by_contra other
    have eqn := count (label t)
    simp [Ne.symm other] at eqn
    have ht : t ∈ Finset.univ.filter (fun u => label u=label t) := by simp
    rw [eqn] at ht
    exact Finset.notMem_empty t ht
  refine ⟨only,?_⟩
  have c : (Finset.univ.filter fun t => label t=W).card=m := by simpa using count W
  have pos : 0<(Finset.univ.filter fun t => label t=W).card := c ▸ positive
  obtain ⟨t,_⟩ := Finset.card_pos.mp pos
  refine ⟨shift t,?_⟩
  rw [←only t]
  exact ⟨incl t,proj t,split t⟩

end MuThree.Application.WordGeneration
