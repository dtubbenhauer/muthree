import Mathlib.CategoryTheory.Preadditive.Opposite
import Applications.FlagScalar
import Applications.FlagPullback
import Applications.FlagCell
import Applications.FlagAdjunction
import Mathlib.Tactic

/-! The successive integral ideal comparisons in 4F.1. Here degree zero
is either the ordinary category of degree-zero maps, or a specified
graded component in its total-Hom category. -/
noncomputable section
namespace MuThree.Application.FlagIdealRoute
open CategoryTheory FlagScalar FlagPullback
variable {O C D : Type} [CommRing O] [Category.{0} C] [Category.{0} D]
  [Preadditive C] [Preadditive D] [Linear O C] [Linear O D]

/-- Removing generic summands other than the unique one containing R
preserves the integral ideal. The complement can contain arbitrary
shifted simples. -/
theorem selected {R W M Z : C} (i : M⟶W) (p : W⟶M) (j : Z⟶W) (q : W⟶Z)
    (split : p≫i+q≫j=𝟙 W) (mi : i≫p=𝟙 M)
    (K E : Type) [Field K] [Category.{0} E] [Preadditive E] [Linear K E]
    (F : C ⥤ E) [F.Additive] (injective : Function.Injective (F.map : End R→_))
    (schur : ∀e : End (F.obj R),∃ k : K,e=k • 𝟙 _)
    (absent : ¬ ∃ a : F.obj R ⟶ F.obj Z, ∃b : F.obj Z ⟶ F.obj R,a≫b=𝟙 _) :
    Ideal.span (compositeScalars (O:=O) R W) = Ideal.span (compositeScalars (O:=O) R M) := by
  congr 1; ext r
  constructor
  · rintro ⟨a,b,hab⟩
    have zero : (a≫q)≫(j≫b)=0 := by
      apply injective
      simp only [F.map_comp,F.map_zero]
      exact FlagCell.through_zero schur absent _ _
    have h : a≫b=(a≫p)≫(i≫b) := by
      calc
        _ = a≫(𝟙 W)≫b := by simp
        _ = (a≫p)≫(i≫b)+(a≫q)≫(j≫b) := by rw [←split,Preadditive.add_comp,Preadditive.comp_add]; simp [Category.assoc]
        _ = _ := by rw [zero,add_zero]
    exact ⟨a≫p,i≫b,h.symm.trans hab⟩
  · rintro ⟨a,b,h⟩
    exact ⟨a≫i,p≫b,by rw [Category.assoc,←Category.assoc i,mi,Category.id_comp,h]⟩

/-- Open parity restriction is surjective on degree-zero mixed maps by
the long exact Hom sequence and JMW 2.8. When the lower has scalar
endomorphisms and its image detects scalars, the entry ideal is preserved. -/
theorem full_restriction {R W : C} (F : C ⥤ D) [F.Linear O]
    (scalar : ∀a : End R,∃r : O,a=r • 𝟙 _)
    (alive : Function.Injective (fun r : O=>r • (𝟙 (F.obj R))))
    (out : Function.Surjective (F.map : (R⟶W)→_))
    (back : Function.Surjective (F.map : (W⟶R)→_)) :
    Ideal.span (compositeScalars (O:=O) (F.obj R) (F.obj W)) = Ideal.span (compositeScalars (O:=O) R W) := by
  congr 1; ext r
  constructor
  · rintro ⟨a,b,h⟩
    obtain ⟨u,rfl⟩:=out a
    obtain ⟨v,rfl⟩:=back b
    obtain ⟨s,eq⟩:=scalar (u≫v)
    have same : s=r := alive (by rw [←F.map_comp,eq,F.map_smul,F.map_id] at h; exact h)
    exact ⟨u,v,same ▸ eq⟩
  · rintro ⟨u,v,h⟩
    exact ⟨F.map u,F.map v,by rw [←F.map_comp,h,F.map_smul,F.map_id]⟩

/-- Degree-zero inclusion into a total-Hom category, with its actual
Hom restrictions. Every homogeneous map of degree zero lifts along it. -/
structure DegreeZero (G : Grades D) (R W : C) where
  embed : C ⥤ D
  [linear : embed.Linear O]
  out (a : R⟶W) : embed.map a∈G.part _ _ 0
  back (a : W⟶R) : embed.map a∈G.part _ _ 0
  liftOut (a : embed.obj R⟶embed.obj W) (h : a∈G.part _ _ 0) : ∃ b : R⟶W,embed.map b=a
  liftBack (a : embed.obj W⟶embed.obj R) (h : a∈G.part _ _ 0) : ∃ b : W⟶R,embed.map b=a
  faithful : Function.Injective (embed.map : End R→_)
attribute [instance] DegreeZero.linear

theorem degree_zero {R W : C} (G : Grades D) (Z : DegreeZero (O:=O) G R W) :
    Ideal.span (compositeScalars (O:=O) R W) =
    Ideal.span (composites (O:=O) G (Z.embed.obj R) (Z.embed.obj W)) := by
  congr 1; ext r
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨Z.embed.map a,Z.embed.map b,Z.out a,Z.back b,by rw [←Z.embed.map_comp,h,Z.embed.map_smul,Z.embed.map_id]⟩
  · rintro ⟨a,b,aa,bb,h⟩
    obtain ⟨u,rfl⟩:=Z.liftOut a aa
    obtain ⟨v,rfl⟩:=Z.liftBack b bb
    exact ⟨u,v,Z.faithful (by simpa [Z.embed.map_smul] using h)⟩

/-- Smooth normalized refinement transports the *degree-zero* integral
ideal through the actual Leray--Hirsch expansion of arbitrary mixed
maps. The specified objects at either end agree through the normalized
pullback, so no shift is lost. -/
theorem refine_flag {R W : C} {C' D' : Type} [Category.{0} C'] [Category.{0} D']
    [Preadditive C'] [Preadditive D'] [Linear O C'] [Linear O D'] {R' W' : C'}
    (G : Grades D) (H : Grades D') (src : DegreeZero (O:=O) G R W) (dst : DegreeZero (O:=O) H R' W')
    (F : D ⥤ D') [F.Additive] [F.Linear O] (L : LerayHirsch G H F)
    (low : dst.embed.obj R'=F.obj (src.embed.obj R)) (high : dst.embed.obj W'=F.obj (src.embed.obj W))
    (negative : ∀d : ℤ,d<0 → ∀a∈G.part (src.embed.obj R) (src.embed.obj R) d,a=0) :
    Ideal.span (compositeScalars (O:=O) R' W')=Ideal.span (compositeScalars (O:=O) R W) := by
  rw [degree_zero G src,degree_zero H dst,low,high]
  exact ideal G H F L negative

/-- The opposite of an O-linear category carries the same O-module law
on the reversed homogeneous morphism space. -/
instance oppositeLinear (O : Type) [CommRing O] (C : Type) [Category.{0} C] [Preadditive C] [Linear O C] :
    Linear O Cᵒᵖ where
  homModule X Y := (opEquiv X Y).module O
  smul_comp _ _ _ r a b := Quiver.Hom.unop_inj (Linear.comp_smul _ _ _ b.unop r a.unop)
  comp_smul _ _ _ a r b := Quiver.Hom.unop_inj (Linear.smul_comp _ _ _ r b.unop a.unop)

/-- The Dynkin projective correspondence is contravariant. Passing to
the opposite target reverses the two mixed maps and preserves their scalar. -/
theorem opposite (R W : C) :
    compositeScalars (O:=O) (Opposite.op R) (Opposite.op W)=compositeScalars (O:=O) R W := by
  ext o
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨b.unop,a.unop,by simpa using congrArg Quiver.Hom.unop h⟩
  · rintro ⟨a,b,h⟩
    exact ⟨b.op,a.op,by simpa using congrArg Quiver.Hom.op h⟩

end MuThree.Application.FlagIdealRoute
