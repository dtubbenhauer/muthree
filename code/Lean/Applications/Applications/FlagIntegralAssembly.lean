import Applications.FlagSelectedLift
import Applications.FlagNormalizedBranch

/-! The web-side integral comparison in 4F.1 using exactly the modular
summand that survives the 4D.1 selection and the same physical full pairing.
The generic and integral mixed maps are obtained by tensoring the original
lattice. Shift-zero and the vanishing of all complementary scalar
composites are derived before using either of the two geometric branches. -/
noncomputable section
namespace MuThree.Application.FlagIntegralAssembly
open CategoryTheory Limits FlagTransfer FlagMultiplicity FlagGeomBranches FlagIntegralGeometry FlagSelectedLift
open MuThree.MixedHom MuThree.BinaryGeometry.Pairing FlagIntegralPairing FlagMissingMatching
open scoped TensorProduct

variable {O K I C G : Type} [CommRing O] [Field K] [DecidableEq I]
  [Category.{0} C] [Preadditive C] [Linear O C] [HasFiniteBiproducts C] [IsIdempotentComplete C]
  [Category.{0} G] [Preadditive G] [Linear K G] [HasFiniteBiproducts G]

private theorem span_all {V : Type} [AddCommGroup V] [Module K V] (P : Presentation)
    (a : State P) (full : Generates P a) (L : (K ⊗[ℤ] lattice P) ≃ₗ[K] V) :
    Submodule.span K (Set.range fun j=>L (1 ⊗ₜ[ℤ] vector P j))=⊤ := by
  apply top_unique
  intro v _
  obtain ⟨c,h⟩:=tensor_generated P a full (L.symm v)
  have eqn : v=c • L (1 ⊗ₜ[ℤ] vector P a) := by simpa using congrArg L h
  rw [eqn]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,rfl⟩)

private theorem tensor_scale {V : Type} [AddCommGroup V] [Module K V] (P : Presentation)
    (L : (K ⊗[ℤ] lattice P) ≃ₗ[K] V) (z : ℤ) (a : State P) :
    L (1 ⊗ₜ[ℤ] vector P (scale P z a))=(z:K) • L (1 ⊗ₜ[ℤ] vector P a) := by
  rw [cast_vector,←TensorProduct.smul_tmul,←L.map_smul]
  apply congrArg L
  change (z • (1:K)) ⊗ₜ[ℤ] vector P a=((z:K) • (1:K)) ⊗ₜ[ℤ] vector P a
  rw [zsmul_eq_mul,smul_eq_mul]

def field {F : IntegralPair} {W R : G} {i j n} (full : FullAt F i j n) (T : Change K F R W) :
    Fibre K F W R where
  incl a:=T.inclusion (1 ⊗ₜ[ℤ] vector _ a)
  proj a:=T.projection (1 ⊗ₜ[ℤ] vector _ a)
  incScale:=tensor_scale _ _
  prScale:=tensor_scale _ _
  incSpan:=span_all _ _ full.1 _
  prSpan:=span_all _ _ full.2.1 _
  compose:=T.compose

theorem map_faithful {A : Characters I C G} (s : O→+*K) (inj : Function.Injective s) (R : C)
    (scalars : ∀r : O,A.generic.map (r • 𝟙 R)=s r • 𝟙 _)
    (source : HZero O R) (target : HZero K (A.generic.obj R)) :
    Function.Injective (A.generic.map : End R→_) := by
  intro a b h
  obtain ⟨c,rfl⟩:=source.scalar a
  obtain ⟨d,rfl⟩:=source.scalar b
  rw [scalars,scalars] at h
  rw [inj (target.faithful h)]

variable [CharZero K]

/-- The only selected numerical input is the upstream normalized unit
row, which the arbitrary-web 4D.1 theorem gives for an actual element
of the modular decomposition. The model of its entire integral lift is
otherwise independent of this individual summand. -/
theorem web {F : IntegralPair} {i j n} (full : FullAt F i j n) (pos : 0<n)
    (A : Characters I C G) [A.generic.Additive] (W : C) (x : I)
    (s : O→+*K) (inj : Function.Injective s)
    (scalars : ∀c : O,A.generic.map (c • 𝟙 (A.parity x))=s c • 𝟙 _)
    (H : HZero O (A.parity x)) (R : HZero K (A.generic.obj (A.parity x)))
    (integral : Change O F (A.parity x) W) (generic : Change K F (A.generic.obj (A.parity x)) (A.generic.obj W))
    (lower : A.generic.obj (A.parity x) ≅ A.IC x 0)
    (S : Split I (A.generic.obj W)) (labels : FlagMissingMatching.Labels S (A.generic.obj (A.parity x)) x)
    (ordinary : ∀a,S.object a ≅ A.IC (S.label a) (S.shift a))
    {E : Type} [Category.{0} E] [Preadditive E] {V : E} (M : Split I V) (scores : Decomposition I)
    (lifts : Integral A W scores M) (equality : ∀a b d,scores.coeff a b d=coeff A a b d)
    (a : Fin M.N) (found : scores.coeff (M.label a) x=one) :
    Nonempty (Web n (FlagNormalizedBranch.pair (O:=O) A x (M.label a)) K) := by
  have nz : 𝟙 (A.generic.obj (A.parity x))≠0 := by
    intro zero
    have z:=congrArg (fun f : End _=>lower.inv≫f≫lower.hom) zero
    exact FlagNormalizedBranch.regularIC A x 0 (by simpa using z)
  have ch:=whole_character A full pos W (A.parity x) (field full generic) nz R.scalar S x labels ordinary
  obtain ⟨_,inc,pr,sec⟩:=integral_retract A W scores M lifts x a found ch
  obtain ⟨Z,u,v,whole,off,id⟩:=complement inc pr sec
  have unit : coeff A (M.label a) x 0=1 := by
    rw [←equality,found];exact Finsupp.single_eq_same
  exact FlagRetained.web full A x (M.label a) (A.parity x) W Z integral generic inc pr u v whole sec off id
    (map_faithful s inj _ scalars H R) H.faithful nz R.scalar lower unit

end MuThree.Application.FlagIntegralAssembly
