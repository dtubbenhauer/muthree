import Applications.FlagMultiplicity
import Applications.OrderCategory
import MuThree.BinaryGeometryPairing
import Mathlib.LinearAlgebra.Span.Basic

/-! Arbitrary-web case of 4D.1. The hypotheses on the web are confined to
the integral rank-one pairing and negative mixed Hom vanishing. Scalar
extension and the split projective Brauer character are used on arbitrary
objects. A characteristic-zero summand and its multiplicity are recovered
from the actual inclusions and projections of a Krull--Schmidt splitting. -/
noncomputable section
namespace MuThree.Application.FlagMissingMatching
open CategoryTheory CategoryTheory.Category FlagMultiplicity
open MuThree.MixedHom MuThree.BinaryGeometry.Pairing
open scoped BigOperators

variable {I C K : Type} [DecidableEq I] [Field K] [Category.{0} C] [Preadditive C] [Linear K C]

/-- The homogeneous mixed Homs after scalar extension. Tensoring an
integral free Hom sends integral generators to a spanning family;
composition and the integral identity of the matching commute with it. -/
structure Fibre (K : Type) [Field K] (F : IntegralPair) (W R : C) [Linear K C] where
  incl : State F.inclusion → (R ⟶ W)
  proj : State F.projection → (W ⟶ R)
  incScale (k : ℤ) (a) : incl (scale _ k a)=(k:K) • incl a
  prScale (k : ℤ) (a) : proj (scale _ k a)=(k:K) • proj a
  incSpan : Submodule.span K (Set.range incl)=⊤
  prSpan : Submodule.span K (Set.range proj)=⊤
  compose (j i) : incl i ≫ proj j=(F.scalar j i:K) • 𝟙 R

private theorem one_span {V : Type} [AddCommGroup V] [Module K V] (P : Presentation)
    (a : State P) (full : Generates P a) (b : State P → V)
    (scales : ∀k v,b (scale P k v)=(k:K) • b v) (spans : Submodule.span K (Set.range b)=⊤)
    (v : V) : ∃ k : K,v=k • b a := by
  have sub : Submodule.span K (Set.range b)≤K ∙ b a := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    obtain ⟨k,rfl⟩ := full t
    rw [scales]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hv := sub (show v∈Submodule.span K (Set.range b) by rw [spans];trivial)
  obtain ⟨k,e⟩ := Submodule.mem_span_singleton.mp hv
  exact ⟨k,e.symm⟩

/-- The actual split maps for all the individually indexed indecomposable
summands. In a graded Krull--Schmidt category these are the biproduct
maps and each summand has a local endomorphism ring. -/
structure Split (I : Type) (W : C) where
  N : ℕ
  label : Fin N → I
  shift : Fin N → ℤ
  object : Fin N → C
  inc (t) : object t ⟶ W
  pr (t) : W ⟶ object t
  diag (t) : inc t ≫ pr t=𝟙 _
  off (t u) (h : t≠u) : inc t ≫ pr u=0
  total : ∑t,pr t ≫ inc t=𝟙 W
  primitive (t) (e : End (object t)) (idempotent : e ≫ e=e) : e=0 ∨ e=𝟙 _

/-- A normalized labelling of all shifts. The two negative-degree
mixed vanishing hypotheses have opposite signs when moved through
the shift. -/
structure Labels {W : C} (S : Split I W) (R : C) (x : I) where
  identifies (j) : Nonempty (R ≅ S.object j) ↔ S.label j=x ∧ S.shift j=0
  shiftedId (j) (h : S.label j=x) : (𝟙 (S.object j) : End _)≠0
  negativeInc (j) (h : S.label j=x) (negative : S.shift j<0) (f:S.object j⟶W) : f=0
  negativePr (j) (h : S.label j=x) (positive : 0<S.shift j) (f:W⟶S.object j) : f=0

/-- Normalized indecomposable models in a graded fibre, independently of any
specific decomposition. Transporting the two homogeneous mixed vanishings
through a summand's isomorphism produces the inverse-sign conditions. -/
structure GradedModels (I C : Type) [Category.{0} C] [Preadditive C] where
  obj : I → ℤ → C
  unique (a b : I) (r t : ℤ) : Nonempty (obj a r ≅ obj b t) ↔ a=b ∧ r=t
  alive (a : I) (r : ℤ) : 𝟙 (obj a r)≠0

omit [DecidableEq I] in
def from_graded {W R : C} (S : Split I W) (x : I) (G : GradedModels I C)
    (matching : R ≅ G.obj x 0) (named : ∀j,S.object j ≅ G.obj (S.label j) (S.shift j))
    (below : ∀d : ℤ,d<0 → ∀f : G.obj x d ⟶ W,f=0)
    (above : ∀d : ℤ,0<d → ∀f : W ⟶ G.obj x d,f=0) : Labels S R x where
  identifies j := by
    constructor
    · rintro ⟨e⟩
      exact (G.unique ..).mp ⟨(named j).symm ≪≫ e.symm ≪≫ matching⟩
    · rintro ⟨h,z⟩
      exact ⟨matching ≪≫ eqToIso (by rw [h,z]) ≪≫ (named j).symm⟩
  shiftedId j _ := by
    intro zero
    have eqn:=congrArg (fun f : End (S.object j)=>(named j).inv ≫ f ≫ (named j).hom) zero
    exact G.alive _ _ (by simpa using eqn)
  negativeInc j h d f := by
    let iso : S.object j ≅ G.obj x (S.shift j) := named j ≪≫ eqToIso (by rw [h])
    have z:=below _ d (iso.inv ≫ f)
    simpa using congrArg (fun m=>iso.hom ≫ m) z
  negativePr j h d f := by
    let iso : S.object j ≅ G.obj x (S.shift j) := named j ≪≫ eqToIso (by rw [h])
    have z:=above _ d (f ≫ iso.hom)
    simpa using congrArg (fun m=>m ≫ iso.inv) z

omit [DecidableEq I] in
private theorem shift_zero {W R : C} {x : I} {S : Split I W} (L : Labels S R x)
    (t) (hx:S.label t=x) : S.shift t=0 := by
  rcases lt_trichotomy (S.shift t) 0 with h|h|h
  · have diag := S.diag t
    rw [L.negativeInc t hx h (S.inc t),Limits.zero_comp] at diag
    exact (L.shiftedId t hx diag.symm).elim
  · exact h
  · have diag := S.diag t
    rw [L.negativePr t hx h (S.pr t),Limits.comp_zero] at diag
    exact (L.shiftedId t hx diag.symm).elim

private theorem factor_iso {U R : C} (nz : (𝟙 R : End R)≠0)
    (a : R⟶U) (b : U⟶R) (retract : a ≫ b=𝟙 R)
    (primitive : ∀e:End U,e ≫ e=e → e=0 ∨ e=𝟙 U) : Nonempty (R ≅ U) := by
  have e : (b ≫ a) ≫ (b ≫ a)=b ≫ a := by simp [Category.assoc,←Category.assoc a b,retract]
  rcases primitive _ e with zero|identity
  · have eqn := congrArg (fun m:End U=>a ≫ m ≫ b) zero
    exact (nz (by simpa [Category.assoc,←Category.assoc a b,retract] using eqn)).elim
  · exact ⟨⟨a,b,retract,identity⟩⟩

variable {F : IntegralPair} {n : ℕ} {i : State F.inclusion} {j : State F.projection}

/-- Over characteristic zero exactly one member of *any* complete
indecomposable decomposition has the matching label, and it is unshifted. -/
theorem generic_unique [CharZero K] {W R : C} (B : Fibre K F W R)
    (full : FullAt F i j n) (pos : 0<n) (nz : (𝟙 R : End R)≠0)
    (scalars : ∀f : End R,∃k : K,f=k • 𝟙 R)
    (S : Split I W) (x : I) (L : Labels S R x) : ∃! t,S.label t=x := by
  classical
  have iz : F.scalar j i≠0 := by intro h;have a:=full.2.2.1;rw [h] at a;simp at a;omega
  have nonzero : B.incl i ≫ B.proj j≠0 := by
    rw [B.compose]; exact smul_ne_zero (by exact_mod_cast iz) nz
  let term (t : Fin S.N) := B.incl i ≫ S.pr t ≫ S.inc t ≫ B.proj j
  have someTerm : ∃t,term t≠0 := by
    by_contra! allZero
    have sum : (∑t,term t)=B.incl i ≫ B.proj j := by
      change (∑t, B.incl i ≫ S.pr t ≫ S.inc t ≫ B.proj j)=_
      simp only [←Category.assoc]
      rw [←Preadditive.sum_comp]
      simp only [Category.assoc]
      rw [←Preadditive.comp_sum,S.total,Category.comp_id]
    exact nonzero (sum.symm.trans (Finset.sum_eq_zero (fun t _=>allZero t)))
  obtain ⟨t,ht⟩ := someTerm
  let a:=B.incl i ≫ S.pr t
  let b:=S.inc t ≫ B.proj j
  obtain ⟨k,hk⟩:=scalars (a ≫ b)
  have kn : k≠0 := by intro z;apply ht;simpa [term,a,b,Category.assoc,z] using hk
  have retr : (k⁻¹ • a) ≫ b=𝟙 R := by rw [Linear.smul_comp,hk,smul_smul,inv_mul_cancel₀ kn,one_smul]
  obtain ⟨iso⟩:=factor_iso nz _ _ retr (S.primitive t)
  have tlabel := ((L.identifies t).mp ⟨iso⟩).1
  refine ⟨t,tlabel,?_⟩
  intro u hu
  by_contra diff
  obtain ⟨other⟩ := (L.identifies u).mpr ⟨hu,shift_zero L u hu⟩
  let ft:=iso.hom ≫ S.inc t
  let fu:=other.hom ≫ S.inc u
  obtain ⟨ct,et⟩ := one_span _ i full.1 B.incl B.incScale B.incSpan ft
  obtain ⟨cu,eu⟩ := one_span _ i full.1 B.incl B.incScale B.incSpan fu
  have ct0 : ct≠0 := by
    intro h
    have z := congrArg (fun f : R⟶W=>f ≫ S.pr t ≫ iso.inv) et
    exact nz (by simpa [ft,Category.assoc,←Category.assoc (S.inc t),S.diag,h] using z)
  have ftz : ft ≫ S.pr u=0 := by simp [ft,Category.assoc,S.off t u (Ne.symm diff)]
  rw [et,Linear.smul_comp,smul_eq_zero] at ftz
  have gen := ftz.resolve_left ct0
  have discarded := congrArg (fun f : R⟶W=>f ≫ S.pr u ≫ other.inv) eu
  exact nz (by simpa [fu,Category.assoc,←Category.assoc (S.inc u),S.diag,
    ←Category.assoc (B.incl i),Linear.smul_comp,gen] using discarded)

/-- At a dividing prime no matching occurs, at any shift. -/
theorem residue_absent (p : ℕ) [CharP K p] {W R : C} (B : Fibre K F W R)
    (full : FullAt F i j n) (dvd : p∣n) (nz : (𝟙 R : End R)≠0)
    (S : Split I W) (x : I) (L : Labels S R x) (t : Fin S.N) : S.label t≠x := by
  intro hx
  obtain ⟨iso⟩ := (L.identifies t).mpr ⟨hx,shift_zero L t hx⟩
  obtain ⟨a,ha⟩ := one_span _ i full.1 B.incl B.incScale B.incSpan (iso.hom ≫ S.inc t)
  obtain ⟨b,hb⟩ := one_span _ j full.2.1 B.proj B.prScale B.prSpan (S.pr t ≫ iso.inv)
  have d : (n:K)=0 := (CharP.cast_eq_zero_iff K p n).mpr dvd
  have z : (F.scalar j i:K)=0 := by
    have e : F.scalar j i=(n:ℤ) ∨ F.scalar j i= -(n:ℤ) := by have := full.2.2.1;omega
    rcases e with h|h <;> simp [h,d]
  have split : (iso.hom ≫ S.inc t) ≫ (S.pr t ≫ iso.inv)=𝟙 R := by
    simp [Category.assoc,←Category.assoc (S.inc t),S.diag]
  rw [ha,hb,Linear.smul_comp,Linear.comp_smul,B.compose,z] at split
  exact nz (by simpa using split.symm)

/-- A complete-DVR lift of a decomposition, indexed by its actual generic
indecomposable constituents. The equivalence is uniqueness of the generic
Krull--Schmidt decomposition of the same lattice. The row formula is
graded projective Brauer reciprocity after evaluation at one (at which all
shifts have weight one). It applies to every label. -/
structure Lift {E : Type} [Category.{0} E] [Preadditive E]
    {W : C} {V : E} (S : Split I W) (T : Split I V) (D : Decomposition I) where
  size : Fin T.N → ℕ
  genericLabel (t) : Fin (size t) → I
  compare : Fin S.N ≃ (t : Fin T.N) × Fin (size t)
  same (j : Fin S.N) : S.label j=genericLabel (compare j).1 (compare j).2
  brauer (t) (y : I) : weight (D.coeff (T.label t) y)=∑j,if genericLabel t j=y then 1 else 0

private theorem count_lift {E : Type} [Category.{0} E] [Preadditive E]
    {W : C} {V : E} {S : Split I W} {T : Split I V} {D : Decomposition I}
    (A : Lift S T D) (x : I) : (∑t,weight (D.coeff (T.label t) x))=∑j,if S.label j=x then 1 else 0 := by
  classical
  simp only [A.brauer]
  rw [←Fintype.sum_sigma']
  symm
  apply Fintype.sum_equiv A.compare
  intro j
  simp only [A.same]

/-- Lemma 4D.1 in the signed web category before transport to flags.
Both fibres use precisely the same full integral pairing. Quantification
over a full decomposition allows arbitrary other summands of the web. -/
theorem missing [CharZero K] {E k : Type} [Field k] [Category.{0} E] [Preadditive E] [Linear k E]
    (p : ℕ) [CharP k p] (dvd : p∣n) (pos : 0<n) (full : FullAt F i j n)
    {W R : C} {V r : E} (generic : Fibre K F W R) (residue : Fibre k F V r)
    (nz : (𝟙 R : End R)≠0) (nzp : (𝟙 r : End r)≠0)
    (scalar : ∀f : End R,∃a : K,f=a • 𝟙 R)
    (S : Split I W) (T : Split I V) (x : I) (ordinary : Labels S R x)
    (modular : Labels T r x) (D : Decomposition I) (A : Lift S T D) :
    ∃t : Fin T.N,T.label t≠x ∧ D.coeff (T.label t) x=one := by
  classical
  obtain ⟨u,hu,unique⟩ := generic_unique generic full pos nz scalar S x ordinary
  have hsum : (∑t,1 * weight (D.coeff (T.label t) x))=1 := by
    simp only [one_mul,count_lift A]
    rw [Finset.sum_eq_single u]
    · simp [hu]
    · intro b _ diff
      exact if_neg (fun h=>diff (unique b h))
    · simp
  obtain ⟨t,_,different,coeff⟩ := missing_matching D x T.label (fun _=>1)
    (fun t _=>residue_absent p residue full dvd nzp T x modular t) hsum
  exact ⟨t,different,coeff⟩

end MuThree.Application.FlagMissingMatching
