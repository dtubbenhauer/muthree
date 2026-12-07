import Applications.HoneycombReducedGeometry
import Applications.PlanarFlowerEvaluation
import Applications.HoneycombDescent
import Applications.WebMaximum

/-! The §5A–B statements on the actual vertices, surviving edges and
six-arc matchings of the signed or forked axial crop. The color matrices
use the global coloring space at each intermediate web. -/
noncomputable section
namespace MuThree.Application.HoneycombVerified
open Honeycomb Honeycomb.Patches DeformedFlower SmallWebs
open CategoryTheory Multiplicity HoneycombExpansion
open scoped Polynomial TensorProduct

/-- Only edges in the physical crop on the exterior of every flower carry
a sliding pigment projector. Off-crop coordinates are fixed by definition. -/
abbrev Outside (L : ℕ) := {e : Edge // used L e ∧ ¬Inside (Hex L) e}

def charts (L : ℕ) (forked : Bool) : ColorGluing.Charts (Hex L) (Outside L → Color) where
  whole := ReducedHoneycomb.Whole L forked
  embed := ReducedHoneycomb.embed L forked
  profile := fun _ z e => ReducedHoneycomb.color z e.val
  target := fun e => periodic e.val
  fixed U z := by
    rw [ReducedHoneycomb.fixed_iff]
    constructor
    · intro h; exact funext (fun e => h _ e.property.2)
    · intro h e exterior
      by_cases crop : used L e
      · exact congrFun h ⟨e,crop,exterior⟩
      · exact z.property.boundary e (Or.inl crop)

/-- Quantitative extraction of a single graded coefficient from the
entire family of projectors over the chosen ordinary coefficient field. -/
private theorem field_estimate {T Label C : Type} [Ring T] [DecidableEq Label] [Category C] [Preadditive C]
    (L : ℕ) (forked : Bool) (q : (Hex L → Bool) → T) (s : HoneycombDescent.Sectors q)
    (D : GradedWeb T Label C (vertices L forked) (boundary L forked)) (large : 8192*(65+1)≤L) :
    ∃l t, 2^(L^2/512) ≤ D.coefficient l t := by
  classical
  let indices := (Finset.univ : Finset (Hex L → Bool)).toList
  let qs := indices.map q
  have each : ∀e∈qs,IsIdempotentElem e ∧ e≠0 := by
    intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    exact s.1 i
  have pairs : qs.Pairwise orth := List.pairwise_map.mpr (Finset.univ.nodup_toList.imp
    (fun {i j} h => ⟨s.2.1 h,s.2.1 h.symm⟩))
  have total : qs.sum=1 := by simpa [qs,indices,Finset.sum_map_toList] using s.2.2
  have square := square_card (r:=(L-2)/8) (L:=L) (by omega)
  have many : 2^squarePacking L ≤ qs.length := by
    simpa [qs,indices,squarePacking] using Nat.pow_le_pow_right (by decide : 0<2) square
  have ports : boundary L forked≤9*(L+1) := by cases forked <;> simp [boundary]
  obtain ⟨p,_,bound⟩ := large_coefficient D.toDecomposition L _ large ports D.state D.uniqueState
    (shift_limit L forked D) qs each pairs total many
  exact ⟨p.1,p.2,by rw [D.coordinate]; exact bound⟩

/-- Local elementary diagram data and the action of the chosen planar
exterior on *all* morphisms. The evaluation is on the whole physical
color spaces at every intermediate configuration, before any fixed
exterior is imposed. -/
structure Diagram (k : Type) [Field k] (L : ℕ) (forked : Bool) where
  LocalCat : Type
  GlueCat : Type
  [locCat : Category.{0} LocalCat]
  [locAdd : Preadditive LocalCat]
  [locLin : Linear k LocalCat]
  [glCat : Category.{0} GlueCat]
  [glAdd : Preadditive GlueCat]
  [glLin : Linear k GlueCat]
  foams : FoamInterpretation
  composition : Composition k foams
  localFoams : PlanarFlower.Local foams composition LocalCat
  planar : PlanarFlower.Plug k (Hex L) LocalCat GlueCat
  evaluation : PlanarFlower.Evaluation localFoams planar (charts L forked)
attribute [instance] Diagram.locCat Diagram.locAdd Diagram.locLin Diagram.glCat Diagram.glAdd Diagram.glLin

variable {k : Type} [Field k] {L : ℕ} {forked : Bool}

abbrev Diagram.algebra (M : Diagram k L forked) :=
  End (PlanarFlower.web M.localFoams M.planar (Finset.univ : Finset (Hex L)))

def Diagram.maps (M : Diagram k L forked) := PlanarFlower.fullMaps M.localFoams M.planar M.evaluation

def Diagram.gluing (M : Diagram k L forked) :
    Gluing M.foams M.composition (ColorGluing.exterior M.maps) Finset.univ M.algebra :=
  ColorGluing.gluing M.maps (PlanarFlower.insertion M.localFoams M.planar M.evaluation Finset.univ)

/-- The matrix of one literal unnormalized insertion is the product
through the coloring space of the physically once-retracted honeycomb.
Its two factors use the embeddings at U and U.erase a, respectively. -/
theorem single_disk (M : Diagram k L forked) (U : Finset (Hex L)) (a : Hex L) (ha : a ∈ U) :
    let C := charts L forked
    let T := PlanarFlower.insertion M.localFoams M.planar M.evaluation U
    C.restrictMatrix (T.eval (T.sandwich a unitArc)) =
      C.restrictMatrix (M.maps.cup U a) * C.restrictMatrix (M.maps.cap U a) :=
  (ColorGluing.gluing M.maps (PlanarFlower.insertion M.localFoams M.planar M.evaluation U)).entry a ha

/-- Elementary coefficient specialization at c=0 in the graded-free endomorphism algebra. -/
structure Specialization (M : Diagram k L forked) where
  [poly : Algebra k[X] M.algebra]
  Index : Type
  [finite : Fintype Index]
  basis : Basis Index k[X] M.algebra
  Ring0 : Type
  [ring0 : Ring Ring0]
  [alg0 : Algebra k Ring0]
  reduce : M.algebra →ₐ[k] Ring0
  fiber (z) : reduce z=0 → ∀i,(basis.repr z i).coeff 0=0
attribute [instance] Specialization.finite Specialization.ring0 Specialization.alg0

variable [CharZero k]
/-- Every one of the actual projectors survives c=0, including every
combination of complementary factors. Relative inputs are full-web
foams and the ordinary zero-fiber evaluation. -/
theorem every_ordinary_sector (M : Diagram k L forked) (A : Specialization M) (choice : Hex L → Bool) :
    letI := A.poly
    let Q := packed M.gluing (mask L choice)
    IsIdempotentElem (A.reduce Q) ∧ A.reduce Q ≠ 0 ∧ ∃i, (A.basis.repr Q i).coeff 0≠0 := by
  letI := A.poly
  have actual := (ordinary_family L M.foams M.composition (ColorGluing.exterior M.maps) M.gluing
    A.basis A.reduce.toRingHom A.fiber).1 choice
  exact ⟨actual.1,actual.2,(DeformedFlower.every_ordinary_sector L M.foams M.composition
    (ColorGluing.exterior M.maps) M.gluing A.basis choice).2⟩

/-- The integral degree-zero endomorphism algebra and its unnormalized
elementary cup–caps. After scalar extension this algebra is the
ordinary homogeneous degree-zero subalgebra of the full special fiber.
The comparison evaluates a single integral diagram in each planar slot. -/
structure Integral {M : Diagram k L forked} (A : Specialization M) [Algebra Dyadic k] where
  D : Type
  [ring : Ring D]
  [alg : Algebra Dyadic D]
  Index : Type
  [finite : Fintype Index]
  basis : Basis Index Dyadic D
  raw : Hex L → D
  ordinaryDegreeZero : Subalgebra k A.Ring0
  ordinary : (k ⊗[Dyadic] D) ≃ₐ[k] ordinaryDegreeZero
  onDiagram (i) : (ordinary (HoneycombDescent.change k D (raw i)) : A.Ring0) =
    A.reduce (M.gluing.sandwich i unitArc)
attribute [instance] Integral.ring Integral.alg Integral.finite

variable [Algebra Dyadic k] {M : Diagram k L forked} {A : Specialization M}

/-- Inclusion of the homogeneous endomorphisms into the full specialized
algebra, which also contains foams of other degrees. -/
def Integral.inclusion (V : Integral A) : (k ⊗[Dyadic] V.D) →ₐ[k] A.Ring0 :=
  V.ordinaryDegreeZero.val.comp V.ordinary.toAlgHom

omit [CharZero k] in
theorem Integral.inclusion_injective (V : Integral A) : Function.Injective V.inclusion :=
  Subtype.val_injective.comp V.ordinary.injective

def Integral.projectors (V : Integral A) (K : Type) [Field K] [CharZero K] [Algebra Dyadic K]
    (f : Hex L → Bool) : K ⊗[Dyadic] V.D :=
  HoneycombDescent.change K V.D (integralPacked L M.foams V.raw f)

/-- All signs, masks and projectors over every characteristic-zero field.
Only the auxiliary field k is used for the color splitting of X³−1. -/
theorem characteristic_zero (V : Integral A) (K : Type) [Field K] [CharZero K] [Algebra Dyadic K] :
    HoneycombDescent.Sectors (V.projectors K) := by
  letI := A.poly
  exact HoneycombDescent.characteristic_zero L M.foams M.composition (ColorGluing.exterior M.maps)
    M.gluing A.basis A.reduce A.fiber V.raw V.basis V.inclusion.toRingHom
    V.inclusion_injective V.onDiagram K

/-- Odd characteristic in 5B.1, on the same normalized product of
the original unnormalized integral cupping and capping diagrams. -/
theorem all_odd_sectors (V : Integral A) (K : Type) [Field K] (p : ℕ)
    [Fact p.Prime] [CharP K p] (odd : p ≠ 2) (choice : Hex L → Bool) :
    letI := HoneycombDescent.oddAlgebra K p odd
    HoneycombDescent.change K V.D (integralPacked L M.foams V.raw choice) ≠ 0 := by
  letI := A.poly
  letI := HoneycombDescent.oddAlgebra K p odd
  exact HoneycombDescent.odd_characteristic L M.foams M.composition (ColorGluing.exterior M.maps)
    M.gluing A.basis A.reduce A.fiber V.raw V.basis V.inclusion.toRingHom
    V.inclusion_injective V.onDiagram K p odd choice

variable (K : Type) [Field K] [CharZero K] [Algebra Dyadic K]
variable {C Label : Type} [Category C] [Preadditive C] [DecidableEq Label]

/-- Ordinary scalar extension of the degree-zero endomorphisms of a web.
The grading is on its full endomorphism algebra. This target-field input
only interprets morphisms and needs no classification of indecomposables. -/
structure OrdinaryWeb (K R E : Type) [Field K] [Ring R] [Algebra K R]
    [Category E] [Preadditive E] [Linear K E] where
  web : E
  grade : End web → ℤ → Prop
  zeroEnd : Subalgebra K (End web)
  degreeZero (f : End web) : f ∈ zeroEnd ↔ grade f 0
  algebra : R ≃ₐ[K] zeroEnd

variable {E : Type} [Category E] [Preadditive E] [Linear K E]

def OrdinaryWeb.endomorphism {R : Type} [Ring R] [Algebra K R] (D : OrdinaryWeb K R E) :
    R →+* End D.web := D.zeroEnd.val.toRingHom.comp D.algebra.toRingHom

omit [CharZero K] [Algebra Dyadic K] in
theorem degree_zero {R J : Type} [Ring R] [Algebra K R] [Fintype J]
    (D : OrdinaryWeb K R E) (q : J → R) (s : HoneycombDescent.Sectors q) :
    HoneycombDescent.Sectors (fun j => D.endomorphism K (q j)) ∧
      ∀j, D.grade (D.endomorphism K (q j)) 0 := by
  let g := D.endomorphism K
  have injective : Function.Injective g := Subtype.val_injective.comp D.algebra.injective
  constructor
  · constructor
    · intro j
      exact ⟨by change g (q j)*g (q j)=g (q j); rw [←map_mul,(s.1 j).1.eq],
        fun h => (s.1 j).2 (injective (h.trans g.map_zero.symm))⟩
    · constructor
      · intro i j ne; change g (q i)*g (q j)=0; rw [←map_mul,s.2.1 ne,map_zero]
      · change ∑j,g (q j)=1; rw [←map_sum,s.2.2,map_one]
  · intro j; exact (D.degreeZero _).mp (D.algebra (q j)).property

/-- The idempotents live over any ordinary characteristic-zero field K.
The dual-canonical Laurent coefficient is an integer. Its categorical
calculation takes place once, in the split reference field k. -/
theorem honeycomb (V : Integral A)
    (W : OrdinaryWeb K (K ⊗[Dyadic] V.D) E)
    (D : GradedWeb (k ⊗[Dyadic] V.D) Label C (vertices L forked) (boundary L forked))
    (large : 8192*(65+1)≤L) :
    let e := fun j => W.endomorphism K (V.projectors K j)
    HoneycombDescent.Sectors e ∧ (∀j, W.grade (e j) 0) ∧ Function.Injective e ∧
    2^(L^2/512) ≤ Fintype.card (Hex L → Bool) ∧ ∃l t, 2^(L^2/512)≤D.coefficient l t := by
  classical
  have s := characteristic_zero V K
  obtain ⟨physical,graded⟩ := degree_zero K W (V.projectors K) s
  have count := s.exponential large
  rw [Finset.card_image_of_injective _ s.distinct,Finset.card_univ] at count
  exact ⟨physical,graded,physical.distinct,count,
    field_estimate L forked (V.projectors k) (characteristic_zero V k) D large⟩

/-- The honeycomb's actual signed leg count and lower bound at each
sufficiently large budget, using split-field canonical coordinates. -/
theorem budgeted_honeycomb (budget : ℕ) (large : 18*(8192*66+1)≤budget) (positive : Bool)
    {M : Diagram k (WebDiskoid.radius budget) positive} {A : Specialization M} (V : Integral A)
    (D : GradedWeb (k ⊗[Dyadic] V.D) Label C (vertices (WebDiskoid.radius budget) positive)
      (boundary (WebDiskoid.radius budget) positive)) :
    boundary (WebDiskoid.radius budget) positive ≤ budget ∧
      ∃l t, 2^(budget^2/165888) ≤ D.coefficient l t := by
  obtain ⟨size,ports,rate⟩ := WebDiskoid.budget_radius budget large
  obtain ⟨l,t,h⟩ := field_estimate (WebDiskoid.radius budget) positive (V.projectors k)
    (characteristic_zero V k) D size
  refine ⟨?_,l,t,le_trans (Nat.pow_le_pow_right (by decide) rate) h⟩
  cases positive <;> simp only [boundary,Bool.false_eq_true,↓reduceIte] <;> omega

/-- Both bounds on the largest single Laurent coefficient in §5B.1.
Its value is computed in the split reference realization, over all
webs (or all-positive webs), labels and shifts in the catalogue. -/
theorem sharp [Linear k C] (T : WebDiskoid.Catalogue k C Label) (abh : WebDiskoid.ABH)
    (budget : ℕ) (large : 18*(8192*66+1)≤budget) (positive : Bool)
    {M : Diagram k (WebDiskoid.radius budget) positive} {A : Specialization M} (V : Integral A)
    (D : GradedWeb (k ⊗[Dyadic] V.D) Label C (vertices (WebDiskoid.radius budget) positive)
      (boundary (WebDiskoid.radius budget) positive))
    (coordinates : WebDiskoid.SameDiagram T (WebDiskoid.radius budget) positive D) :
    IsGreatest (WebDiskoid.spectrum T budget positive) (WebDiskoid.maximum T budget positive) ∧
    2^(budget^2/165888) ≤ WebDiskoid.maximum T budget positive ∧
    WebDiskoid.maximum T budget positive ≤ 2^(4*budget^2) := by
  obtain ⟨legs,l,t,low⟩ := budgeted_honeycomb budget large positive V D
  have ports : (T.dual coordinates.picture).legs=boundary (WebDiskoid.radius budget) positive :=
    (Fintype.card_congr coordinates.ports).trans (WebDiskoid.axial_port_number _ _)
  have seen : D.coefficient l t ∈ WebDiskoid.spectrum T budget positive := by
    refine ⟨coordinates.picture,ports.le.trans legs,?_,l,t,(coordinates.coordinate l t).symm⟩
    rintro rfl i
    rw [coordinates.sign]
    cases coordinates.ports i <;> rfl
  have ub : BddAbove (WebDiskoid.spectrum T budget positive) :=
    ⟨_,WebDiskoid.upper T abh budget positive⟩
  have hit : WebDiskoid.maximum T budget positive ∈ WebDiskoid.spectrum T budget positive :=
    Nat.sSup_mem ⟨_,seen⟩ ub
  exact ⟨⟨hit,fun _ h => le_csSup ub h⟩,low.trans (le_csSup ub seen),WebDiskoid.upper T abh budget positive _ hit⟩

omit [Algebra Dyadic k] in
/-- The natural-number rank of the full foam projector on the physical
periodic exterior, indexed by genuine fixed colorings (5A, displayed rank
formula). Each complementary flower contributes a factor of twenty. -/
theorem fixed_mask_rank (M : Diagram k L forked) (choice : Hex L → Bool) :
    let U := (Finset.univ : Finset (Hex L))
    let actual := (PlanarFlower.insertion M.localFoams M.planar M.evaluation U).eval
      (packed M.gluing (mask L choice))
    let select := fun x : ReducedHoneycomb.Fixed L forked U => x.val
    (actual.submatrix select select).rank = 20^(Finset.univ.filter (fun a => choice a = false)).card := by
  classical
  let U := (Finset.univ : Finset (Hex L))
  let xs := mask L choice
  let S := M.gluing
  let two : (2 : k) ≠ 0 := by norm_num
  let C := normalized M.foams M.composition (ColorGluing.exterior M.maps) two
  have copy := image_packed S (xs ++ xs) (fun _ _ => Finset.mem_univ _) two
  have once := image_packed S xs (fun _ _ => Finset.mem_univ _) two
  have square : packed S (xs ++ xs)=packed S xs * packed S xs := by simp [packed]
  rw [square,(packed_idem S xs (fun _ _ => Finset.mem_univ _) two).eq, once] at copy
  have idem : IsIdempotentElem (Packing.sector C U xs) := by
    simpa [Packing.sector,C,U] using copy.symm
  let states := ReducedHoneycomb.fixedEquiv L forked U
  let select := fun x : ReducedHoneycomb.Fixed L forked U => x.val
  let full := (PlanarFlower.insertion M.localFoams M.planar M.evaluation U).eval (packed S xs)
  have reindex : (full.submatrix select select).rank = (compress S.full (packed S xs)).rank :=
    (Matrix.rank_submatrix (full.submatrix select select) states states).symm
  have count : xs.countP (fun p => !p.2) = (Finset.univ.filter (fun a => choice a = false)).card := by
    dsimp only [xs,mask]
    rw [List.countP_map,List.countP_eq_length_filter]
    rw [←List.toFinset_card_of_nodup (Finset.univ.nodup_toList.filter _),List.toFinset_filter]
    simp
  change (full.submatrix select select).rank = _
  rw [reindex,once,Packing.sector_rank C U xs (mask_nodup L choice) (fun _ _ => Finset.mem_univ _) idem,count]
  simp [xs,mask,U]

end MuThree.Application.HoneycombVerified
