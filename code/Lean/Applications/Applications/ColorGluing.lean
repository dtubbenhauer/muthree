import Applications.UndeformedSectors

/-! Restriction of semisimple foam matrices to one exterior coloring.

The middle object of a cap–cup composite is indexed by its own set of full
colorings. The embedding for that set and the unchanged exterior pigments
determine exactly which terms of the ordinary matrix product can survive.
This works for every mask of unretracted disks and every exterior profile. -/

noncomputable section
namespace MuThree.Application.ColorGluing
open SmallWebs Packing DeformedFlower

structure Charts (I Profile : Type) [DecidableEq I] where
  whole : Finset I → Type
  [finite (U : Finset I) : Fintype (whole U)]
  [decide (U : Finset I) : DecidableEq (whole U)]
  embed (U : Finset I) : States U ↪ whole U
  profile (U : Finset I) : whole U → Profile
  target : Profile
  fixed (U : Finset I) (x : whole U) : x ∈ Set.range (embed U) ↔ profile U x = target
attribute [instance] Charts.finite Charts.decide

variable {I Profile K : Type} [DecidableEq I] [Field K] (C : Charts I Profile)

namespace Charts

abbrev FullMat (U V : Finset I) (K : Type) := Matrix (C.whole U) (C.whole V) K

/-- A colored foam vertical on the exterior preserves each of its pigments. -/
def Vertical {U V : Finset I} (M : C.FullMat U V K) : Prop :=
  ∀ x y, C.profile U x ≠ C.profile V y → M x y = 0

def restrictMatrix {U V : Finset I} : C.FullMat U V K →ₗ[K] Mat U V K where
  toFun M := M.submatrix (C.embed U) (C.embed V)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_one (U : Finset I) :
    C.restrictMatrix (1 : C.FullMat U U K) = 1 := by
  classical
  ext x y
  simp [restrictMatrix, Matrix.one_apply]

theorem embedded_profile {U : Finset I} (x : States U) :
    C.profile U (C.embed U x) = C.target := (C.fixed U _).mp ⟨x,rfl⟩

theorem outside {U V : Finset I} {M : C.FullMat U V K} (h : C.Vertical M)
    (x : States U) (y : C.whole V) (hy : y ∉ Set.range (C.embed V)) :
    M (C.embed U x) y = 0 := by
  apply h
  rw [C.embedded_profile x]
  exact fun e => hy ((C.fixed V y).mpr e.symm)

theorem vertical_mul {U V W : Finset I} {M : C.FullMat U V K} {N : C.FullMat V W K}
    (hm : C.Vertical M) (hn : C.Vertical N) : C.Vertical (M*N) := by
  intro x z different
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro y _
  by_cases h : C.profile U x = C.profile V y
  · rw [hn y z (fun e => different (h.trans e)), mul_zero]
  · rw [hm x y h, zero_mul]

/-- Compression of a product of rectangular matrices. The sum initially
ranges over all intermediate colorings. The discarded terms vanish, and
each remaining coloring occurs once by injectivity of the middle chart. -/
theorem restrict_mul {U V W : Finset I} {M : C.FullMat U V K} (N : C.FullMat V W K)
    (h : C.Vertical M) :
    C.restrictMatrix (M*N) = C.restrictMatrix M * C.restrictMatrix N := by
  classical
  ext i j
  let weight (k : C.whole V) := M (C.embed U i) k * N k (C.embed W j)
  change (∑ k, weight k) = ∑ k : States V, weight (C.embed V k)
  let keep := (Finset.univ : Finset (States V)).map (C.embed V)
  calc
    _ = ∑ k ∈ keep, weight k := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      have excluded : k ∉ Set.range (C.embed V) := by
        rintro ⟨j,rfl⟩
        exact hk (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
      simp [weight,C.outside h i k excluded]
    _ = _ := by simp [keep]

end Charts

/-- Matrices on whole coloring spaces of a family of physical webs, before
an exterior coloring is selected. Stacking and interchange here are
equalities of unrestricted foam evaluations. -/
structure FullMaps (F : FoamInterpretation) (H : Composition K F) where
  cap (U : Finset I) (a : I) : C.FullMat (U.erase a) U K
  cup (U : Finset I) (a : I) : C.FullMat U (U.erase a) K
  glue (U : Finset I) (a : I) : ArcEnds K →ₗ[K] C.FullMat (U.erase a) (U.erase a) K
  cylinder (U : Finset I) (a : I) (ha : a ∈ U) : glue U a unitArc = 1
  stacking (U : Finset I) (a : I) (ha : a ∈ U) :
    cap U a * cup U a = glue U a (H.stack (F.p flower) (F.i flower))
  apart (U : Finset I) (a b : I) (ha : a ∈ U) (hb : b ∈ U) (hne : a ≠ b) :
    (cup U b * cap U b) * cup U a = cup U a * (cup (U.erase a) b * cap (U.erase a) b)
  cap_vertical (U : Finset I) (a : I) (ha : a ∈ U) : C.Vertical (cap U a)
  cup_vertical (U : Finset I) (a : I) (ha : a ∈ U) : C.Vertical (cup U a)

variable {C} {F : FoamInterpretation} {H : Composition K F} (G : FullMaps C F H)

def exterior : Exterior (I:=I) F H where
  cap U a := C.restrictMatrix (G.cap U a)
  cup U a := C.restrictMatrix (G.cup U a)
  glue U a := C.restrictMatrix.comp (G.glue U a)
  cylinder U a ha := by
    change C.restrictMatrix (G.glue U a unitArc)=1
    rw [G.cylinder U a ha,C.restrict_one]
  stacking U a ha := by
    change C.restrictMatrix (G.cap U a) * C.restrictMatrix (G.cup U a) =
      C.restrictMatrix (G.glue U a (H.stack (F.p flower) (F.i flower)))
    rw [← C.restrict_mul _ (G.cap_vertical U a ha), G.stacking U a ha]
  apart U a b ha hb hne := by
    let V := U.erase a
    have bv : b ∈ V := Finset.mem_erase.mpr ⟨hne.symm,hb⟩
    have product := congrArg (C.restrictMatrix (K:=K)) (G.apart U a b ha hb hne)
    rw [C.restrict_mul _ (C.vertical_mul (G.cup_vertical U b hb) (G.cap_vertical U b hb)),
        C.restrict_mul _ (G.cup_vertical U b hb),
        C.restrict_mul _ (G.cup_vertical U a ha),
        C.restrict_mul _ (G.cup_vertical V b bv)] at product
    exact product

variable {A : Type} [Ring A] [Algebra K A]

/-- The universal algebra acts on the whole boundary-coloring space.
The factorization is the evaluation of one composite foam on that whole
space through the actual, once-retracted intermediate web. -/
structure Insertion (U : Finset I) (A : Type) [Ring A] [Algebra K A] where
  eval : A →ₐ[K] C.FullMat U U K
  sandwich (a : I) : ArcEnds K →ₗ[K] A
  stack (a : I) (ha : a ∈ U) : sandwich a unitArc * sandwich a unitArc =
    sandwich a (H.stack (F.p flower) (F.i flower))
  apart (a b : I) (ha : a ∈ U) (hb : b ∈ U) (hne : a ≠ b) :
    Commute (sandwich a unitArc) (sandwich b unitArc)
  factor (a : I) (ha : a ∈ U) :
    eval (sandwich a unitArc) = G.cup U a * G.cap U a

def gluing {U : Finset I} (P : Insertion G U A) : Gluing F H (exterior G) U A where
  sandwich := P.sandwich
  stack := P.stack
  apart := P.apart
  full := ⟨C.whole U,C.embed U,P.eval⟩
  vertical a ha i k hk := by
    change P.eval (P.sandwich a unitArc) (C.embed U i) k=0
    rw [P.factor a ha]
    exact C.outside (C.vertical_mul (G.cup_vertical U a ha) (G.cap_vertical U a ha)) i k hk
  entry a ha := by
    change C.restrictMatrix (P.eval (P.sandwich a unitArc)) =
      C.restrictMatrix (G.cup U a)*C.restrictMatrix (G.cap U a)
    rw [P.factor a ha,C.restrict_mul _ (G.cup_vertical U a ha)]

end MuThree.Application.ColorGluing
