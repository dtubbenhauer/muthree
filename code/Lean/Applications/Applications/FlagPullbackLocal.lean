import Applications.FlagPullback
import Applications.OrderCategory
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Tactic

/-! Indecomposability under smooth flag refinement, Lemma 4D.1.
The graded Hom formula for the flag bundle supplies positive-degree
natural classes and bounded-below base morphisms. Their positive-degree
contribution to any degree-zero endomorphism is nilpotent. -/
noncomputable section
namespace MuThree.Application.FlagPullback
open CategoryTheory Limits
variable {C D : Type} [Category.{0} C] [Category.{0} D] [Preadditive C] [Preadditive D]
  (G : Grades C) (H : Grades D) (F : C ⥤ D) [F.Additive] (X : C)

private def minus {V : Type} [Category.{0} V] [Preadditive V] {Y : V} (x y : End Y) : End Y := x-y
private def times {V : Type} [Category.{0} V] {Y : V} (x y : End Y) : End Y := x*y

/-- Products are controlled by the degree on the base; natural operations
on the fibre may be composed in any order. -/
def filtration (k : ℕ) : Submodule ℤ (End (F.obj X)) :=
  Submodule.span ℤ {v | ∃ d : ℤ,d ≤ -(k:ℤ) ∧ ∃ a : End X, a∈G.part X X d ∧
    ∃ t : F ⟶ F,v=F.map a ≫ t.app X}

omit [F.Additive] in
private theorem term (k : ℕ) (d : ℤ) (le : d ≤ -(k:ℤ)) (a : End X)
    (mem : a∈G.part X X d) (t : F ⟶ F) :
    (F.map a ≫ t.app X)∈filtration G F X k :=
  Submodule.subset_span ⟨d,le,a,mem,t,rfl⟩

omit [F.Additive] in
private theorem mult (k l : ℕ) (a b : End (F.obj X))
    (ha : a∈filtration G F X k) (hb : b∈filtration G F X l) :
    a*b∈filtration G F X (k+l) := by
  induction ha,hb using Submodule.span_induction₂ with
  | mem_mem u v hu hv =>
    obtain ⟨d,hd,x,hx,η,rfl⟩ := hu
    obtain ⟨e,he,y,hy,θ,rfl⟩ := hv
    have eqn : times (F.map x ≫ η.app X) (F.map y ≫ θ.app X) =
        F.map (y ≫ x) ≫ (θ ≫ η).app X := by
      simp only [times,End.mul_def,Category.assoc,F.map_comp,NatTrans.comp_app]
      rw [←θ.naturality_assoc x]
    change times _ _∈_
    rw [eqn]
    exact term G F X _ (e+d) (by omega) _ (G.comp_mem _ _ _ _ hy hx) _
  | zero_left => simp
  | zero_right => simp
  | add_left u v z _ _ _ hu hv => simpa only [add_mul] using Submodule.add_mem _ hu hv
  | add_right u v z _ _ _ hv hz => simpa only [mul_add] using Submodule.add_mem _ hv hz
  | smul_left c u v _ _ h => simpa only [smul_mul_assoc] using Submodule.smul_mem _ c h
  | smul_right c u v _ _ h => simpa only [mul_smul_comm] using Submodule.smul_mem _ c h

omit [F.Additive] in
private theorem pure (a : End X) (ha : a∈G.part X X 0) : F.map a∈filtration G F X 0 := by
  simpa using term G F X 0 0 (by simp) a ha (𝟙 F)

private theorem nil (bound : ∃ N : ℕ, ∀ (d : ℤ),d ≤ -(N:ℤ) → ∀a∈G.part X X d,a=0)
    (u : End (F.obj X)) (hu : u∈filtration G F X 1) : IsNilpotent u := by
  obtain ⟨N,below⟩ := bound
  have power (k : ℕ) : u^k∈filtration G F X k := by
    induction k with
    | zero => simpa using pure G F X _ (G.id_mem X)
    | succ k ih => simpa [pow_succ] using mult G F X k 1 _ _ ih hu
  have bot : filtration G F X N≤⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨d,lt,a,ha,t,rfl⟩
    simp [below d lt a ha]
  exact ⟨N,(Submodule.mem_bot ℤ).mp (bot (power _))⟩

omit [F.Additive] in
private theorem leading (L : LerayHirsch G H F) (u : End (F.obj X)) (hu : u∈H.part _ _ 0) :
    ∃ a : End X,a∈G.part _ _ 0 ∧ minus u (F.map a)∈filtration G F X 1 := by
  obtain ⟨a,ha,h⟩ := L.expand u hu
  refine ⟨a 0,by simpa [L.unitDeg] using ha 0,?_⟩
  let component (j : Fin (L.N+1)) : End (F.obj X) := F.map (a j) ≫ (L.classMap j).app X
  have eqn : minus u (F.map (a 0))=∑j ∈ Finset.univ.erase 0,component j := by
    rw [minus,h,←Finset.sum_erase_add _ _ (Finset.mem_univ 0)]
    simp [L.unitMap,component]
  rw [eqn]
  apply Submodule.sum_mem
  intro j hj
  have pos := L.positive _ (Finset.mem_erase.mp hj).1
  exact term G F X 1 _ (by omega) _ (ha j) _

/-- A unit constant coefficient plus lower-order base terms is invertible
in the *actual* total endomorphism ring after pullback. -/
private theorem lift_unit (bound : ∃ N : ℕ, ∀ d : ℤ,d ≤ -(N:ℤ) → ∀a∈G.part X X d,a=0)
    (v : End (F.obj X)) (u : (End X)ˣ) (hinv : ((u⁻¹:(End X)ˣ):End X)∈G.part X X 0)
    (tail : minus v (F.map (u:End X))∈filtration G F X 1) : IsUnit v := by
  let U := Units.map (F.mapEnd X) u
  let residual := ((U⁻¹ : (End (F.obj X))ˣ) : End (F.obj X))*(v-(U:End _))
  have hp := mult G F X 0 1 _ _ (pure G F X _ hinv) tail
  have hn := nil G F X bound residual hp
  have eqn : v=(U:End _)*(1+residual) := by rw [mul_add,mul_one,show (U:End _)*residual=v-(U:End _) by unfold residual; rw [←mul_assoc,Units.mul_inv,one_mul]]; abel
  rw [eqn]
  exact U.isUnit.mul hn.isUnit_one_add

/-- The homogeneous endomorphism ring over the residue field or a complete
valuation ring is local on an indecomposable parity sheaf (Krull--Schmidt).
The full flag can introduce new homogeneous endomorphisms; nevertheless
all idempotents of degree zero are still trivial. -/
theorem idempotents (L : LerayHirsch G H F)
    (bound : ∃ N : ℕ, ∀ d : ℤ,d ≤ -(N:ℤ) → ∀a∈G.part X X d,a=0)
    (locality : ∀a : End X,a∈G.part X X 0 → ∃u : (End X)ˣ, ((u⁻¹:(End X)ˣ):End X)∈G.part X X 0 ∧
        ((u:End X)=a ∨ (u:End X)=1-a))
    (e : End (F.obj X)) (homogeneous : e∈H.part _ _ 0) (square : e*e=e) : e=0 ∨ e=1 := by
  obtain ⟨a,ha,tail⟩ := leading G H F X L e homogeneous
  obtain ⟨u,hi,yes|yes⟩ := locality a ha
  · have unit := lift_unit G F X bound e u hi (yes ▸ tail)
    exact Or.inr (unit.mul_right_injective (by simpa only [mul_one] using square : e*e=e*1))
  · have rem : minus (1-e) (F.map (u:End X))∈filtration G F X 1 := by
      rw [minus,yes,F.map_sub]
      have one : F.map (1 : End X)=(1 : End (F.obj X)) := F.map_id X
      rw [one]
      change minus (1-e) (minus (1 : End (F.obj X)) ((F.mapEnd X) a))∈_
      rw [show minus (1-e) (minus (1 : End (F.obj X)) ((F.mapEnd X) a))= -minus e ((F.mapEnd X) a) by unfold minus; abel]
      exact Submodule.neg_mem _ tail
    have unit := lift_unit G F X bound (1-e) u hi rem
    have zero : (1-e)*e=0 := by rw [sub_mul,one_mul,square,sub_self]
    exact Or.inl (unit.mul_right_injective (by simpa only [mul_zero] using zero : (1-e)*e=(1-e)*0))

end MuThree.Application.FlagPullback
