import Applications.FlagSmoothLower
import Applications.FlagGeometricTail

/-! The smooth lower flag support of §4F.1. The calculation of its
Schubert rank conditions is separate from the general geometry of a
flag bundle, smooth descent and the cohomology of shifted constant sheaves.
All geometric comparison laws below are uniform on the indicated spaces. -/
noncomputable section
namespace MuThree.Application.FlagSmoothCohomology
open CategoryTheory Limits FlagSmoothLower FlagGeomBranches FlagPullback FlagRefinedIdeals
open PermutationRank Layered

structure Properties (P : Type) where
  smooth : Set P → Prop
  connected : Set P → Prop
  closed : Set P → Prop

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
variable {D : ℕ} {P I : Type}

/-- Full flags in the same fibre of the ordinary projection retaining
the listed dimensions. Thus over one fixed flag the fibre is a product
of complete flag varieties on its successive vector-space quotients. -/
def incidence (dims : Set ℕ) : Set (Relative k V D) :=
  {z | ∀j∈dims,z.F j=z.E j}

def schubert (w : Perm D) : Set (Relative k V D) := {z | Bruhat z.w w}

theorem triples_incidence :
    schubert (k:=k) (V:=V) (triples D)=incidence (Set.range (3*·)) := by
  ext z
  change Bruhat z.w (triples D) ↔ ∀j∈Set.range (3*·),z.F j=z.E j
  rw [schubert_fiber k V z]
  constructor
  · rintro h _ ⟨j,rfl⟩;exact h j
  · intro h j;exact h _ ⟨j,rfl⟩

/-- All orbit closures in a partial flag chart and their ordinary
rank-locus pullbacks. The same fibre and descent laws cover each choice
of retained dimensions and each smooth surjective partial projection. -/
structure Base (k V : Type) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (D : ℕ) (P I : Type) where
  dimension : Module.finrank k V=D
  full : Properties (Relative k V D)
  target : Properties P
  forget : Relative k V D→P
  support : I→Set P
  longest : I→Perm D
  right : ℕ→Prop
  left : ℕ→Prop
  ranks : P→ℕ→ℕ→ℕ
  rowBlocks (i) : FlagLongest.Blocks right (longest i)
  colBlocks (i) : FlagLongest.Blocks left (longest i).symm
  readRank (z) (a) : right a → ∀b,left b → ranks (forget z) a b=rank z.w a b
  orbitClosure (z : P) (i) : z∈support i ↔ ∀a,right a → ∀b,left b → rank (longest i) a b ≤ ranks z a b
  orbitClosed (i) : target.closed (support i)
  flagBundles (dims : Set ℕ) : full.smooth (incidence dims) ∧ full.connected (incidence dims)
  smoothDescent (Y : Set P) : full.smooth (forget ⁻¹' Y) → target.smooth Y
  connectedImage (Y : Set P) : full.connected (forget ⁻¹' Y) → target.connected Y

/-- Interpolation between the retained dimensions derives the complete
rank locus of the inverse image of each partial orbit closure. -/
theorem Base.preimage (B : Base k V D P I) (i : I) :
    B.forget ⁻¹' (B.support i)=schubert (B.longest i) := by
  ext z
  change B.forget z∈B.support i ↔ Bruhat z.w (B.longest i)
  rw [B.orbitClosure]
  constructor
  · intro H r s
    have first (a : ℕ) (ha : B.right a) : rank (B.longest i) a s≤rank z.w a s := by
      obtain ⟨c,d,hc,hd,cs,sd,down⟩:=B.colBlocks i s
      have bound (t : ℕ) (ht : B.left t) :
          rank (B.longest i).symm t a≤rank z.w.symm t a := by
        rw [inverse_rank,inverse_rank,←B.readRank z a ha t ht]
        exact H a ha t ht
      simpa only [inverse_rank] using FlagLongest.interpolate _ _ cs sd down (bound c hc) (bound d hd)
    obtain ⟨a,b,ha,hb,ar,rb,down⟩:=B.rowBlocks i r
    exact FlagLongest.interpolate _ _ ar rb down (first a ha) (first b hb)
  · intro H a ha b hb
    rw [B.readRank z a ha b hb]
    exact H a b

theorem Base.lower (B : Base k V D P I) (i : I) (longest : B.longest i=triples D) :
    B.target.closed (B.support i) ∧ B.target.smooth (B.support i) ∧ B.target.connected (B.support i) := by
  have fibre:=B.flagBundles (Set.range (3*·))
  have h : B.forget ⁻¹' (B.support i)=incidence (Set.range (3*·)) :=
    (B.preimage i).trans ((congrArg schubert longest).trans triples_incidence)
  exact ⟨B.orbitClosed i,B.smoothDescent _ (h ▸ fibre.1),B.connectedImage _ (h ▸ fibre.2)⟩

variable {O C E : Type} [CommRing O] [Category.{0} C] [Preadditive C] [Linear O C]
  [Category.{0} E] [Preadditive E]

/-- Ordinary equivariant cohomology, with no negative degrees. On a
connected support the degree-zero class of the unit evaluates to one.
The support may be the full double flag, two partial flags, or an open
subspace of either. -/
structure Cohomology (O : Type) [CommRing O] (P : Type) (T : Properties P) where
  H : Set P → ℕ → ModuleCat.{0} O
  one (Y) : H Y 0
  evaluate (Y) : T.connected Y → H Y 0 ≃ₗ[O] O
  unit (Y) (h : T.connected Y) : evaluate Y h (one Y)=1

/-- Constant objects here include closed pushforward and the normalization
shift. Its fully faithful adjunction followed by Hom-to-cohomology
identifies the endomorphisms on any closed support. -/
structure Constants {T : Properties P} (H : Cohomology O P T) (C : Type)
    [Category.{0} C] [Preadditive C] [Linear O C] where
  sheaf : Set P→ℤ→C
  endomorphisms (Y) (s : ℤ) : T.closed Y → End (sheaf Y s) ≃ₗ[O] H.H Y 0
  unit (Y) (s : ℤ) (h : T.closed Y) : endomorphisms Y s h (𝟙 _)=H.one Y

/-- Normalized parity extension on a smooth orbit closure is its shifted
constant sheaf. This identification is requested on all smooth supports
of the chart, independently of the parabolic permutation. -/
structure Parities {T : Properties P} {H : Cohomology O P T} (Q : Constants H C)
    (support : I→Set P) (parity : I→C) where
  shift (i : I) : ℤ
  smooth (i : I) : T.smooth (support i) → (parity i≅Q.sheaf (support i) (shift i))

def hzero {B : Base k V D P I} {H : Cohomology O P B.target} {Q : Constants H C}
    {parity : I→C} (R : Parities Q B.support parity) (i : I) (longest : B.longest i=triples D) :
    HZero O (parity i) := by
  obtain ⟨closed,sm,con⟩:=B.lower i longest
  let e:=R.smooth i sm
  refine ⟨((Linear.homCongr O e e).trans (Q.endomorphisms _ _ closed)).trans (H.evaluate _ con),?_⟩
  change H.evaluate _ con (Q.endomorphisms _ _ closed ((e.inv ≫ 𝟙 _) ≫ e.hom))=1
  rw [Category.comp_id,Iso.inv_hom_id,Q.unit,H.unit]

def Cohomology.degree {T : Properties P} (H : Cohomology O P T) (Y : Set P) (d : ℤ) : ModuleCat.{0} O :=
  if 0≤d then H.H Y d.toNat else ModuleCat.of O (Fin 0→O)

/-- In the total Hom category, the self-Homs of every shifted closed
constant are ordinary cohomology. Reading that cohomology in degree d
means zero in strictly negative degrees and H^d otherwise. -/
structure Total {T : Properties P} {H : Cohomology O P T} (Q : Constants H C)
    (F : C ⥤ E) (G : Grades E) where
  homogeneous {X Y : C} (a : X⟶Y) : F.map a∈G.part _ _ 0
  compared (Y) (s d : ℤ) : T.closed Y →
    G.part (F.obj (Q.sheaf Y s)) (F.obj (Q.sheaf Y s)) d ≃+
      (H.degree Y d)

theorem negative {B : Base k V D P I} {H : Cohomology O P B.target} {Q : Constants H C}
    {parity : I→C} (R : Parities Q B.support parity) (i : I) (longest : B.longest i=triples D)
    {F : C ⥤ E} {G : Grades E} (U : Total Q F G) : Negative G (F.obj (parity i)) := by
  obtain ⟨closed,sm,_⟩:=B.lower i longest
  let e:=R.smooth i sm
  intro d hd a ha
  let b:=F.map e.inv ≫ a ≫ F.map e.hom
  have ab : b∈G.part _ _ d := by
    have h:=G.comp_mem 0 (d+0) (F.map e.inv) (a≫F.map e.hom) (U.homogeneous _) (G.comp_mem _ _ _ _ ha (U.homogeneous _))
    simpa only [zero_add,add_zero] using h
  have z : b=0 := by
    let equiv:=U.compared (B.support i) (R.shift i) d closed
    have impossible : ¬0≤d:=not_le.mpr hd
    have small : Subsingleton (H.degree (B.support i) d) := by
      simp only [Cohomology.degree,if_neg impossible];infer_instance
    have eqn:=equiv.injective (@Subsingleton.elim _ small (equiv ⟨b,ab⟩) (equiv 0))
    exact congrArg Subtype.val eqn
  have eqn:=congrArg (fun f=>F.map e.hom≫f≫F.map e.inv) z
  simpa [b,Category.assoc,←F.map_comp] using eqn

/-- A uniform flag chart on all the parity labels of a coefficient
category, including the comparison to its normalized orbit names. -/
structure Realization (O : Type) [CommRing O] (C : Type) [Category.{0} C] [Preadditive C] [Linear O C]
    (parity : I→C) (name : I→Option (Perm D)) where
  k : Type
  [field : Field k]
  V : Type
  [add : AddCommGroup V]
  [module : Module k V]
  [finite : FiniteDimensional k V]
  P : Type
  base : Base k V D P I
  names (i) : name i=some (base.longest i)
  groups : Cohomology O P base.target
  constants : Constants groups C
  objects : Parities constants base.support parity
attribute [instance] Realization.field Realization.add Realization.module Realization.finite

variable {parity : I→C} {name : I→Option (Perm D)} (R : Realization O C parity name)

def Realization.h0 (i : I) (h : name i=some (triples D)) : HZero O (parity i) :=
  hzero R.objects i (Option.some.inj ((R.names i).symm.trans h))

theorem Realization.noNegative {F : C⥤E} {G : Grades E} (S : Total R.constants F G)
    (i : I) (h : name i=some (triples D)) : Negative G (F.obj (parity i)) :=
  negative R.objects i (Option.some.inj ((R.names i).symm.trans h)) S

/-- Transport the identity-normalized scalar identification along the
canonical fixed-flag or open closed-cell identification. -/
def along {X Y : C} (e : X≅Y) (H : HZero O Y) : HZero O X := by
  refine ⟨(Linear.homCongr O e e).trans H.evaluate,?_⟩
  change H.evaluate ((e.inv≫𝟙 _)≫e.hom)=1
  rw [Category.comp_id,Iso.inv_hom_id,H.id]

open FlagRoute in
def partialName {J : Type} [DecidableEq J] {full : Stage (Perm D)} (T : Route J D full)
    (i : T.flags.I) : Option (Perm D) :=
  ((T.refineLeft.label i).bind T.refineRight.label).bind T.fixFlag.label

open FlagRoute in
theorem partial_label {J : Type} [DecidableEq J] {full : Stage (Perm D)} {T : Route J D full} {i x}
    (S : Survives T i x) : partialName T S.onFlags=some x := by
  simp only [partialName,S.refineLeft,Option.bind_some,S.refineRight,S.fixFlag]

end MuThree.Application.FlagSmoothCohomology
