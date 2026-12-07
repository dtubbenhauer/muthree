import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! Integral and generic steps in Lemma 4F.1. Projective summands are
corners of homogeneous matrix spaces. The scalar on the common simple
generic summand is forced by the functor laws and the nonzero restrictions;
it need not be postulated separately for each functor. -/
noncomputable section
namespace MuThree.Application.FlagScalar
open CategoryTheory

section Corners
variable {A B : Type} [Ring A] [Ring B] {m n : Type} [Fintype m] [Fintype n]

/-- A homogeneous matrix represents a map between two graded free modules with
specified shifts. Multiplication by the two homogeneous projectors imposes the
source and target projective corners. -/
def corner (e : Matrix m m A) (f : Matrix n n A) (T : Matrix n m A) := f*T*e=T

/-- Lift a matrix entry by entry with its prescribed degree, then project on both
sides. This is the integral surjectivity on mixed maps for cyclotomic quotient
projectives. The rectangle of matrix degrees is arbitrary. -/
theorem quotient_corner (q : A →+* B) (e : Matrix m m A) (f : Matrix n n A)
    (he : e*e=e) (hf : f*f=f) (degree : n → m → Set A) (target : n → m → Set B)
    (lift : ∀ i j, ∀ b ∈ target i j, ∃ a ∈ degree i j, q a=b)
    (graded : ∀ T : Matrix n m A, (∀ i j, T i j ∈ degree i j) →
      ∀ i j, (f*T*e) i j ∈ degree i j)
    (M : Matrix n m B) (hm : ∀i j, M i j∈target i j)
    (fixed : corner (e.map q) (f.map q) M) :
    ∃ T : Matrix n m A, (∀i j,T i j∈degree i j) ∧ corner e f T ∧ T.map q = M := by
  choose L bound image using fun i j => lift i j (M i j) (hm i j)
  let T : Matrix n m A := Matrix.of L
  have mapped : T.map q=M := by ext i j; exact image i j
  refine ⟨f*T*e,graded _ bound,?_,?_⟩
  · change f * (f*T*e) * e = f*T*e
    simp only [←Matrix.mul_assoc]
    rw [hf,Matrix.mul_assoc (f*T),he]
  · simpa only [RingHom.mapMatrix_apply,Matrix.map_mul,mapped] using fixed

end Corners
section Scalar
variable {K C D : Type} [Field K] [Category.{0} C] [Category.{0} D] [Preadditive C] [Preadditive D]
  [Linear K C] [Linear K D]

/-- A nonzero retract of an object with scalar endomorphisms over a field
exhausts the object. Applied to each of the two generic functors, this derives
the vanishing of all the remaining summands. -/
theorem scalar_retract {X S : D} (i : S ⟶ X) (p : X ⟶ S) (sec : i ≫ p = 𝟙 S)
    (alive : 𝟙 S ≠ 0) (scalars : ∀ a : End X, ∃ c : K, a=c • 𝟙 X) :
    p ≫ i = 𝟙 X := by
  obtain ⟨c,hc⟩ := scalars (p ≫ i)
  have hi : i ≠ 0 := by
    intro zero
    exact alive (by simpa [zero] using sec.symm)
  have fixes : c • i=i := by
    calc
      c • i = i ≫ (c • 𝟙 X) := by simp [Linear.comp_smul]
      _ = i ≫ (p ≫ i) := by rw [hc]
      _ = i := by rw [←Category.assoc,sec,Category.id_comp]
  have z : (c-1) • i=0 := by simp [sub_smul,fixes]
  obtain hc1|h0 := smul_eq_zero.mp z
  · simpa [sub_eq_zero.mp hc1] using hc
  · exact (hi h0).elim

/-- Once the common generic constituent is nonzero in a target, every endomorphism
acts there by its compression on that constituent. Only its occurrence as a
retract and scalar endomorphisms on the target are required. -/
theorem compress (F : C ⥤ D) [F.Linear K] {X S : C} (i : S ⟶ X) (p : X ⟶ S)
    (sec : i ≫ p=𝟙 S) (alive : 𝟙 (F.obj S) ≠ 0)
    (scalars : ∀ a : End (F.obj X), ∃ c : K, a=c • 𝟙 _)
    (a : End X) (c : K) (compressed : i ≫ a ≫ p = c • 𝟙 S) :
    F.map a = c • 𝟙 (F.obj X) := by
  have secF : F.map i ≫ F.map p=𝟙 _ := by simpa using congrArg F.map sec
  have iso := scalar_retract (K:=K) (F.map i) (F.map p) secF alive scalars
  have mapped : F.map i ≫ F.map a ≫ F.map p=c • 𝟙 _ := by
    simpa [F.map_smul] using congrArg F.map compressed
  calc
    F.map a = (F.map p ≫ F.map i) ≫ F.map a ≫ (F.map p ≫ F.map i) := by simp [iso]
    _ = F.map p ≫ (F.map i ≫ F.map a ≫ F.map p) ≫ F.map i := by simp [Category.assoc]
    _ = c • 𝟙 _ := by rw [mapped]; simp [Linear.comp_smul,Linear.smul_comp,iso]
end Scalar

section Branch
variable {O K C Ck D Dk : Type} [CommRing O] [Field K]
  [Category.{0} C] [Category.{0} Ck] [Category.{0} D] [Category.{0} Dk]
  [Preadditive Ck] [Preadditive D] [Preadditive Dk] [Linear K Ck] [Linear O D] [Linear K Dk]
  (s : O →+* K) (base : C ⥤ Ck) (F : C ⥤ D) (ext : D ⥤ Dk)
  (Fk : Ck ⥤ Dk) [Fk.Linear K]

/-- An integral functor and its generic counterpart commute up to natural
isomorphism. A scalar in the integral image must equal the common generic
compression after applying the coefficient embedding. -/
theorem branch_value (commutes : F ⋙ ext ≅ base ⋙ Fk)
    (scale : ∀ (T : D) (r : O), ext.map (r • 𝟙 T) = s r • 𝟙 _)
    {X : C} {S : Ck} (i : S ⟶ base.obj X) (p : base.obj X ⟶ S) (sec : i ≫ p=𝟙 S)
    (alive : 𝟙 (Fk.obj S)≠0)
    (scalars : ∀ e : End (Fk.obj (base.obj X)), ∃ k : K, e=k • 𝟙 _)
    (a : End X) (c : K) (middle : i ≫ base.map a ≫ p=c • 𝟙 S)
    (r : O) (integral : F.map a=r • 𝟙 _ ) : s r=c := by
  have hc := compress Fk i p sec alive scalars _ c middle
  have hn := commutes.hom.naturality a
  change ext.map (F.map a) ≫ _ = _ ≫ Fk.map (base.map a) at hn
  rw [integral,scale,hc,Linear.smul_comp,Linear.comp_smul,Category.id_comp,Category.comp_id] at hn
  have nonzero : commutes.hom.app X ≠ 0 := by
    intro zero
    have dead : 𝟙 (Fk.obj (base.obj X))=0 := by
      calc
        _ = commutes.inv.app X ≫ commutes.hom.app X := (commutes.inv_hom_id_app X).symm
        _ = 0 := by simp [zero]
    have secF : Fk.map i ≫ Fk.map p=𝟙 (Fk.obj S) := by simpa using congrArg Fk.map sec
    apply alive
    calc
      _ = Fk.map i ≫ (𝟙 (Fk.obj (base.obj X))) ≫ Fk.map p := by simpa using secF.symm
      _ = 0 := by simp [dead]
  have diff : (s r-c) • commutes.hom.app X=0 := by rw [sub_smul,hn,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp diff).resolve_right nonzero)
end Branch

section Compare
variable {O C D E : Type} [CommRing O] [Category.{0} C] [Category.{0} D] [Category.{0} E]
  [Preadditive D] [Preadditive E] [Linear O D] [Linear O E]

def compositeScalars (X Y : D) : Set O :=
  {r | ∃ u : X ⟶ Y, ∃ v : Y ⟶ X, u ≫ v = r • 𝟙 X}

/-- Compare the actual two integral composition ideals. Each functor is required
to be full only on the two mixed Hom spaces needed for the comparison.
The generic scalar of any endomorphism is computed in the common source. -/
theorem integral_ideals {K Ck Dk Ek : Type} [Field K]
    [Category.{0} Ck] [Category.{0} Dk] [Category.{0} Ek]
    [Preadditive Ck] [Preadditive Dk] [Preadditive Ek] [Linear K Ck] [Linear K Dk] [Linear K Ek]
    (s : O →+* K) (embed : Function.Injective s) (base : C ⥤ Ck)
    (F : C ⥤ D) (G : C ⥤ E) (d : D ⥤ Dk) (e : E ⥤ Ek)
    (Fk : Ck ⥤ Dk) [Fk.Linear K] (Gk : Ck ⥤ Ek) [Gk.Linear K]
    (sf : F ⋙ d ≅ base ⋙ Fk) (sg : G ⋙ e ≅ base ⋙ Gk)
    (fd : ∀ (T : D) (r : O), d.map (r • 𝟙 T)=s r • 𝟙 _)
    (ge : ∀ (T : E) (r : O), e.map (r • 𝟙 T)=s r • 𝟙 _)
    (X Y : C) {S : Ck} (i : S ⟶ base.obj X) (p : base.obj X ⟶ S) (sec : i ≫ p=𝟙 S)
    (schur : ∀a : End S, ∃c : K, a=c • 𝟙 _)
    (lf : 𝟙 (Fk.obj S) ≠ 0) (lg : 𝟙 (Gk.obj S) ≠ 0)
    (xf : ∀a : End (F.obj X), ∃r : O, a=r • 𝟙 _)
    (xg : ∀a : End (G.obj X), ∃r : O, a=r • 𝟙 _)
    (xkf : ∀a : End (Fk.obj (base.obj X)), ∃c : K, a=c • 𝟙 _)
    (xkg : ∀a : End (Gk.obj (base.obj X)), ∃c : K, a=c • 𝟙 _)
    (liftF : Function.Surjective (F.map : (X ⟶ Y) → _) ∧ Function.Surjective (F.map : (Y ⟶ X) → _))
    (liftG : Function.Surjective (G.map : (X ⟶ Y) → _) ∧ Function.Surjective (G.map : (Y ⟶ X) → _)) :
    Ideal.span (compositeScalars (O:=O) (F.obj X) (F.obj Y)) =
      Ideal.span (compositeScalars (O:=O) (G.obj X) (G.obj Y)) := by
  congr 1
  ext r
  have compare (a : End X) (u v : O) (hu : F.map a=u • 𝟙 _) (hv : G.map a=v • 𝟙 _) : u=v := by
    obtain ⟨c,hc⟩ := schur (i ≫ base.map a ≫ p)
    apply embed
    exact (branch_value s base F d Fk sf fd i p sec lf xkf a c hc u hu).trans
      (branch_value s base G e Gk sg ge i p sec lg xkg a c hc v hv).symm
  constructor
  · rintro ⟨u,v,h⟩
    obtain ⟨a,rfl⟩ := liftF.1 u
    obtain ⟨b,rfl⟩ := liftF.2 v
    obtain ⟨t,ht⟩ := xg (G.map (a ≫ b))
    have eqn := compare (a ≫ b) r t (by simpa using h) ht
    exact ⟨G.map a,G.map b,by simpa [eqn] using ht⟩
  · rintro ⟨u,v,h⟩
    obtain ⟨a,rfl⟩ := liftG.1 u
    obtain ⟨b,rfl⟩ := liftG.2 v
    obtain ⟨t,ht⟩ := xf (F.map (a ≫ b))
    have eqn := compare (a ≫ b) t r ht (by simpa using h)
    exact ⟨F.map a,F.map b,by simpa [eqn] using ht⟩
end Compare

end MuThree.Application.FlagScalar
