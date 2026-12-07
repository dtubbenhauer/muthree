import Applications.FlowerFiber
import Applications.FlagMissingMatching

/-! The field and shift assertions of 2A.1 for actual categorical maps.
A field realization tensors the homogeneous Hom groups; its graded bases
are indexed by coefficients of the literal flower's mixed closure. -/
noncomputable section
namespace MuThree.Application.Flower
open CategoryTheory CategoryTheory.Category MuThree.SmallWebs MuThree.MixedHom FlagMissingMatching
open BinaryGeometry.Pairing

variable {C K:Type} [Field K] [Category.{0} C] [Preadditive C] [Linear K C]
variable {F:FoamInterpretation}

def Splits (W R:C) := ∃i:R⟶W, ∃p:W⟶R,i≫p=𝟙 R
def Twice (W R:C) := ∃i j:R⟶W, ∃p q:W⟶R,i≫p=𝟙 R ∧ j≫q=𝟙 R ∧ j≫p=0 ∧ i≫q=0

private theorem scalar_exists {V:Type} [AddCommGroup V] [Module K V] {P:Presentation}
    (f:State P→V) (x:State P) (full:Generates P x)
    (scaleLaw:∀k:ℤ,∀a,f (scale _ k a)=(k:K) • f a)
    (span:Submodule.span K (Set.range f)=⊤) (v:V) : ∃ k:K,v=k • f x := by
  have inc : Submodule.span K (Set.range f) ≤ K ∙ f x := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    obtain ⟨k,rfl⟩:=full a
    rw [scaleLaw]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have inside:v∈Submodule.span K (Set.range f):=by rw [span];trivial
  obtain ⟨k,eq⟩:=Submodule.mem_span_singleton.mp (inc inside)
  exact ⟨k,eq.symm⟩

variable {W R:C} (B:Fibre K (F.hom flower) W R)

private theorem scalar_composition (p i:K) :
    (i • B.incl (F.i flower)) ≫ (p • B.proj (F.p flower)) =
      composite F p i • 𝟙 R := by
  rw [Linear.smul_comp,Linear.comp_smul,B.compose,smul_smul,smul_smul]
  congr 1
  unfold composite
  ring

include B in
/-- The classification is expressed on all morphisms in the actual fibre.
No assertion that the two reduced foams form bases of field Homs is used. -/
theorem field_objects (nz:(𝟙 R:End R)≠0) :
    (Splits W R ↔ (2:K)≠0) ∧ ¬Twice W R := by
  obtain ⟨genI,genP,_,_⟩:=(ring_and_theta F).1
  have inc:=scalar_exists B.incl (F.i flower) genI B.incScale B.incSpan
  have pr:=scalar_exists B.proj (F.p flower) genP B.prScale B.prSpan
  have faithful:=smul_left_injective K nz
  obtain ⟨one,two⟩:=residue_fields F K
  constructor
  · constructor
    · rintro ⟨i,p,h⟩
      obtain ⟨a,rfl⟩:=inc i;obtain ⟨b,rfl⟩:=pr p
      rw [scalar_composition] at h
      exact one.mp ⟨b,a,faithful (h.trans (one_smul K _).symm)⟩
    · intro h
      obtain ⟨p,i,eq⟩:=one.mpr h
      exact ⟨i • B.incl (F.i _),p • B.proj (F.p _),by rw [scalar_composition,eq,one_smul]⟩
  · rintro ⟨i,j,p,q,hi,hj,off₁,off₂⟩
    obtain ⟨a,rfl⟩:=inc i;obtain ⟨c,rfl⟩:=inc j;obtain ⟨b,rfl⟩:=pr p;obtain ⟨d,rfl⟩:=pr q
    rw [scalar_composition] at hi hj off₁ off₂
    exact two ⟨b,d,a,c,faithful (hi.trans (one_smul K _).symm),faithful (hj.trans (one_smul K _).symm),
      faithful (off₁.trans (zero_smul K _).symm),faithful (off₂.trans (zero_smul K _).symm)⟩

/-- Turning a boundary and extending a homogeneous free basis over a field
gives bases in the two complementary degrees of the mixed closure. -/
structure ShiftFibre (K:Type) [Field K] (W:C) (M:ℤ→C) [Linear K C] where
  up (s:ℤ) (t:Double.Diagram.Table) : Double.Diagram.bracket 0 (mixed flower)=some t →
    _root_.Basis (Fin (t.getD (0,(flower.b:ℤ)-s) 0)) K (M s ⟶ W)
  down (s:ℤ) (t:Double.Diagram.Table) : Double.Diagram.bracket 0 (mixed flower)=some t →
    _root_.Basis (Fin (t.getD (0,(flower.b:ℤ)-(-s)) 0)) K (W ⟶ M s)

private theorem eq_zero_basis {V:Type} [AddCommGroup V] [Module K V] {n:ℕ}
    (b:_root_.Basis (Fin n) K V) (hn:n=0) (v:V) : v=0 := by
  apply b.repr.injective
  ext j
  have bound:=j.isLt
  omega

theorem no_shifted_object {M:ℤ→C} (S:ShiftFibre K W M) (s:ℤ) (hs:s≠0) (nz:(𝟙 (M s):End _)≠0) :
    ¬Splits W (M s) := by
  obtain ⟨t,raw,allShifts⟩:=flower_shifted_rank
  rintro ⟨i,p,retract⟩
  rcases allShifts s hs with zero|zero
  · have vanish:=eq_zero_basis (S.up s t raw) zero i
    exact nz (by simpa [vanish] using retract.symm)
  · have vanish:=eq_zero_basis (S.down s t raw) zero p
    exact nz (by simpa [vanish] using retract.symm)

end MuThree.Application.Flower
