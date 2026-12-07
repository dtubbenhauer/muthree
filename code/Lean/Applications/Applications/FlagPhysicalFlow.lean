import Applications.FlagPhysicalOrder

/-! MPT's generic web labels and the residue matching. Distinctness of the
two canonical-flow labels follows from the actual saturated endomorphism
order. The label of the residue matching follows from its scalar
endomorphisms, its integral character and the generic diagonal. -/
noncomputable section
namespace MuThree.Application.FlagPhysicalOrder
open CategoryTheory Idempotents Limits OrderCategory FlagOrderMultiplicity FlagOriginal FlagMultiplicity
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {n : ℕ} (B : Pair n) {I : Type} [DecidableEq I]

/-- General canonical-flow labelling of the nonelliptic web basis at
any fixed cut, with MPT Proposition 5.27's own-term property. -/
structure Canonical (C : Type) [Category.{0} C] [Preadditive C] [HasFiniteBiproducts C]
    (I : Type) [DecidableEq I] where
  Web : Type
  object : Web → Karoubi C
  label : Web → I
  injective : Function.Injective label
  ordinary : Ordinary I C
  own (v : Web) : 0<ordinary.char (object v) (label v) 0

theorem distinct_objects (M : Medium B ℚ) (hn : n≠0) :
    ¬Nonempty ((toKaroubi M.C).obj M.matching ≅ (toKaroubi M.C).obj M.web) := by
  let N:=normalized B M
  obtain ⟨Q,⟨r⟩,a,b,_,⟨w⟩⟩:=surviving B.order.standard n B.order.sq N.change
    (Nat.cast_ne_zero.mpr hn) N.incl N.proj N.small N.large
  rintro ⟨e⟩
  exact (a.2 _ _ (r.symm ≪≫ e ≪≫ w)).elim a.1 b.1

def flow (M : Medium B ℚ) (hn : n≠0) (G : Canonical M.C I) (r w : G.Web)
    (hr : G.object r≅(toKaroubi M.C).obj M.matching)
    (hw : G.object w≅(toKaroubi M.C).obj M.web) : Flow B I M where
  character:=G.ordinary
  lower:=G.label r
  upper:=G.label w
  different:=fun h=>distinct_objects B M hn ⟨hr.symm ≪≫ eqToIso (congrArg G.object (G.injective h)) ≪≫ hw⟩
  low:=by rw [←G.ordinary.invariant _ _ ⟨hr⟩]; exact G.own r
  high:=by rw [←G.ordinary.invariant _ _ ⟨hw⟩]; exact G.own w

/-- A degree-zero scalar end ring makes the matching indecomposable over
every field, regardless of whether n vanishes in that field. -/
theorem scalar_match {K : Type} [Field K] (M : Medium B K)
    (scalars : End ((toKaroubi M.C).obj M.matching) ≃+* K) :
    Indecomposable ((toKaroubi M.C).obj M.matching) := by
  apply indecomposable_of_idempotents
  · intro z
    change (1 : End ((toKaroubi M.C).obj M.matching))=0 at z
    have h:=congrArg scalars z
    simp only [map_one,map_zero] at h
    exact one_ne_zero h
  · intro a idm
    have h : scalars a * scalars a=scalars a := by rw [←map_mul,idm]
    have zero : scalars a*(scalars a-1)=0 := by rw [mul_sub,h,mul_one,sub_self]
    rcases mul_eq_zero.mp zero with z|z
    · exact Or.inl (scalars.injective (z.trans (map_zero scalars).symm))
    · exact Or.inr (scalars.injective ((sub_eq_zero.mp z).trans (map_one scalars).symm))

/-- The label and shift of the matching are recovered from the generic
unshifted atom and the diagonal of each normalized Brauer row. -/
theorem residue_match {p : ℕ} [Fact p.Prime] (M : Medium B ℚ) (G : Flow B I M)
    (P : Medium B (ZMod p)) (hn : n≠0) (A : Brauer I P.C)
    (scalars : End ((toKaroubi P.C).obj P.matching) ≃+* ZMod p)
    (zeroShift : A.shifts 0 ≅ 𝟭 (Karoubi P.C))
    (baseR : A.char ((toKaroubi P.C).obj P.matching)=G.character.char ((toKaroubi M.C).obj M.matching)) :
    Nonempty ((toKaroubi P.C).obj P.matching≅A.projective G.lower) := by
  obtain ⟨i,d,⟨e⟩⟩:=A.classification _ (scalar_match B P scalars)
  have genericR:=(generic_web B.order.standard n (Nat.cast_ne_zero.mpr hn) B.order.sq
    (normalized B M) G.character _ _ G.different G.low G.high).1
  have occurs := genericR i d
  rw [←baseR,A.invariant _ _ ⟨e⟩,A.graded,sub_self,A.coefficients.diagonal] at occurs
  have h : G.lower=i ∧ d=0 := by simpa [atom,eq_comm (a:=1)] using occurs
  rcases h with ⟨rfl,rfl⟩
  exact ⟨e ≪≫ zeroShift.app _⟩

end MuThree.Application.FlagPhysicalOrder
