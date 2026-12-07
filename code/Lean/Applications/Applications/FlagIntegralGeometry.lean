import Applications.FlagIdealIso
import Applications.FlagLocalGeneric
import Applications.SchubertLocal
import Mathlib.Tactic

/-! The integral local form in 4F.1. The comparison is made for the
actual chosen lower/upper pair at every stage. Each edge below consists
of functors or mixed Hom data; no equality of ideals between stages is
taken as an input. -/
noncomputable section
namespace MuThree.Application.FlagIntegralGeometry
open CategoryTheory Limits FlagScalar FlagPullback FlagIdealRoute
open scoped BigOperators

structure Objects (O : Type) [CommRing O] where
  C : Type
  [cat : Category.{0} C]
  [add : Preadditive C]
  [lin : Linear O C]
  lower : C
  upper : C
attribute [instance] Objects.cat Objects.add Objects.lin
variable {O K : Type} [CommRing O] [Field K]
def Objects.ideal (P : Objects O) := Ideal.span (compositeScalars (O:=O) P.lower P.upper)

def Objects.op (P : Objects O) : Objects O := ⟨P.Cᵒᵖ,Opposite.op P.lower,Opposite.op P.upper⟩

theorem Objects.op_ideal (P : Objects O) : P.op.ideal=P.ideal := by
  change Ideal.span (compositeScalars (O:=O) (Opposite.op P.lower) (Opposite.op P.upper))=_
  exact congrArg Ideal.span (opposite P.lower P.upper)

/-- Common integral Dynkin projectives, their generic scalar extension
and the multiplicity-one generic top simple of the lower projective. -/
structure Source (K : Type) [Field K] where
  C : Type
  [c : Category.{0} C]
  Kc : Type
  [kc : Category.{0} Kc]
  [ka : Preadditive Kc]
  [kl : Linear K Kc]
  base : C ⥤ Kc
  X : C
  W : C
  S : Kc
  incl : S⟶base.obj X
  proj : base.obj X⟶S
  splits : incl≫proj=𝟙 S
  schur (e : End S) : ∃k : K,e=k • 𝟙 _
attribute [instance] Source.c Source.kc Source.ka Source.kl

/-- Cyclotomic quotient on one side and restriction/frame-bundle descent
of the Dynkin anti-equivalence on the other. The latter uses the opposite
target explicitly. The two mixed-surjectivity obligations are precisely
quotient_corner and the complementary Hom exact sequence in JMW. -/
structure Branch (s : O→+*K) (P : Source K) (A : Objects O) where
  G : Type
  [c : Category.{0} G]
  [a : Preadditive G]
  [l : Linear K G]
  integral : P.C ⥤ A.C
  change : A.C ⥤ G
  generic : P.Kc ⥤ G
  [lin : generic.Linear K]
  naturality : integral ⋙ change ≅ P.base ⋙ generic
  scalars (T : A.C) (r : O) : change.map (r • 𝟙 T)=s r • 𝟙 _
  lower : integral.obj P.X ≅ A.lower
  upper : integral.obj P.W ≅ A.upper
  survives : 𝟙 (generic.obj P.S)≠0
  closed (a : End (integral.obj P.X)) : ∃r : O,a=r • 𝟙 _
  simple (a : End (generic.obj (P.base.obj P.X))) : ∃r : K,a=r • 𝟙 _
  out : Function.Surjective (integral.map : (P.X⟶P.W)→_)
  back : Function.Surjective (integral.map : (P.W⟶P.X)→_)
attribute [instance] Branch.c Branch.a Branch.l Branch.lin

theorem partial_flags (s : O→+*K) (faith : Function.Injective s) (P : Source K)
    (web flags : Objects O) (F : Branch s P web) (G : Branch s P flags.op) : web.ideal=flags.ideal := by
  rw [←flags.op_ideal]
  unfold Objects.ideal
  rw [←scalar_conjugate F.lower F.upper,←scalar_conjugate G.lower G.upper]
  exact integral_ideals s faith P.base F.integral G.integral F.change G.change F.generic G.generic
    F.naturality G.naturality F.scalars G.scalars P.X P.W P.incl P.proj P.splits P.schur
    F.survives G.survives F.closed G.closed F.simple G.simple ⟨F.out,F.back⟩ ⟨G.out,G.back⟩

/-- A single flag-bundle pullback on total Hom, with its integral
degree-zero realizations on either side. -/
structure Refinement (P Q : Objects O) where
  C : Type
  D : Type
  [c : Category.{0} C]
  [d : Category.{0} D]
  [ca : Preadditive C]
  [da : Preadditive D]
  [cl : Linear O C]
  [dl : Linear O D]
  srcGrade : Grades C
  dstGrade : Grades D
  src : DegreeZero (O:=O) srcGrade P.lower P.upper
  dst : DegreeZero (O:=O) dstGrade Q.lower Q.upper
  pull : C⥤D
  [additive : pull.Additive]
  [linear : pull.Linear O]
  flagFormula : LerayHirsch srcGrade dstGrade pull
  lower : IsoZero dstGrade (dst.embed.obj Q.lower) (pull.obj (src.embed.obj P.lower))
  upper : IsoZero dstGrade (dst.embed.obj Q.upper) (pull.obj (src.embed.obj P.upper))
  negative (d : ℤ) (h : d<0) (a : End (src.embed.obj P.lower)) (hom : a∈srcGrade.part _ _ d) : a=0
attribute [instance] Refinement.c Refinement.d Refinement.ca Refinement.da Refinement.cl Refinement.dl
  Refinement.additive Refinement.linear

theorem refine_preserves {P Q : Objects O} (F : Refinement P Q) : Q.ideal=P.ideal := by
  unfold Objects.ideal
  rw [degree_zero F.dstGrade F.dst,degree_zero F.srcGrade F.src,graded_conjugate F.lower F.upper]
  exact ideal F.srcGrade F.dstGrade F.pull F.flagFormula F.negative

/-- Used both for fixing a full flag (an equivalence) and for the open
restriction to Y. Fullness on mixed Hom suffices; the rest of the
ambient categories need not be equivalent. -/
structure Restrict (P Q : Objects O) where
  functor : P.C ⥤ Q.C
  [linear : functor.Linear O]
  lower : functor.obj P.lower ≅ Q.lower
  upper : functor.obj P.upper ≅ Q.upper
  scalar (a : End P.lower) : ∃r : O,a=r • 𝟙 _
  faithfulScalar : Function.Injective (fun r : O=>r • 𝟙 (functor.obj P.lower))
  out : Function.Surjective (functor.map : (P.lower⟶P.upper)→_)
  back : Function.Surjective (functor.map : (P.upper⟶P.lower)→_)
attribute [instance] Restrict.linear

theorem restrict_preserves {P Q : Objects O} (F : Restrict P Q) : Q.ideal=P.ideal := by
  unfold Objects.ideal
  rw [←scalar_conjugate F.lower F.upper]
  exact full_restriction F.functor F.scalar F.faithfulScalar F.out F.back

/-- A normalized full-rank-one integral web pairing, evaluated on its two
generators; both maps are obtained by scalar extension from the integral word.
The unique selected lift is specified by the actual decomposition of W. -/
structure Web (n : ℕ) (P : Objects O) (K : Type) [Field K] where
  whole : P.C
  other : P.C
  i : P.upper⟶whole
  p : whole⟶P.upper
  j : other⟶whole
  q : whole⟶other
  split : p≫i+q≫j=𝟙 whole
  matched : i≫p=𝟙 P.upper
  Kc : Type
  [cat : Category.{0} Kc]
  [add : Preadditive Kc]
  [linear : Linear K Kc]
  base : P.C⥤Kc
  [mapAdd : base.Additive]
  faithful : Function.Injective (base.map : End P.lower→_)
  schur (a : End (base.obj P.lower)) : ∃r : K,a=r • 𝟙 _
  absent : ¬∃a : base.obj P.lower⟶base.obj other,∃b : base.obj other⟶base.obj P.lower,a≫b=𝟙 _
  genIn : P.lower⟶whole
  genOut : whole⟶P.lower
  generateIn (a : P.lower⟶whole) : ∃r : O,a=r • genIn
  generateOut (b : whole⟶P.lower) : ∃r : O,b=r • genOut
  pairing : genIn≫genOut=(n:O) • 𝟙 P.lower
  faithfulScalar : Function.Injective (fun r : O=>r • 𝟙 P.lower)
attribute [instance] Web.cat Web.add Web.linear Web.mapAdd

theorem web_ideal {n : ℕ} {P : Objects O} (A : Web n P K) : P.ideal=Ideal.span {(n:O)} := by
  unfold Objects.ideal
  rw [←selected A.i A.p A.j A.q A.split A.matched K A.Kc A.base A.faithful A.schur A.absent]
  apply le_antisymm <;> apply Ideal.span_le.mpr
  · rintro r ⟨a,b,h⟩
    obtain ⟨u,rfl⟩:=A.generateIn a
    obtain ⟨v,rfl⟩:=A.generateOut b
    rw [Linear.smul_comp,Linear.comp_smul,A.pairing,smul_smul,smul_smul] at h
    rw [←A.faithfulScalar h]
    apply Ideal.mul_mem_left; apply Ideal.subset_span; simp
  · rintro _ (rfl : _=(n:O))
    exact Ideal.subset_span ⟨A.genIn,A.genOut,A.pairing⟩

end MuThree.Application.FlagIntegralGeometry
