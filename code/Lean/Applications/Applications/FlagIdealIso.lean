import Applications.FlagIdealRoute

/-! Isomorphism-invariance of the integral scalar ideal, both in
degree-zero categories and inside total graded Hom. -/
noncomputable section
namespace MuThree.Application.FlagIdealRoute
open CategoryTheory FlagScalar FlagPullback
variable {O C : Type} [CommRing O] [Category.{0} C] [Preadditive C] [Linear O C]
  {X W Y V : C}

private theorem transport_comp (e : X ≅ Y) (f : W ≅ V) (a : X⟶W) (b : W⟶X)
    (c : O) (h : a≫b=c • 𝟙 X) :
    (e.inv≫a≫f.hom)≫(f.inv≫b≫e.hom)=c • 𝟙 Y := by
  simp only [Category.assoc,Iso.hom_inv_id_assoc]
  rw [←Category.assoc a,h,Linear.smul_comp,Category.id_comp,Linear.comp_smul,Iso.inv_hom_id]

theorem scalar_conjugate (e : X ≅ Y) (f : W ≅ V) :
    compositeScalars (O:=O) X W=compositeScalars (O:=O) Y V := by
  ext c
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨e.inv≫a≫f.hom,f.inv≫b≫e.hom,transport_comp e f a b c h⟩
  · rintro ⟨a,b,h⟩
    exact ⟨e.hom≫a≫f.inv,f.hom≫b≫e.inv,transport_comp e.symm f.symm a b c h⟩

structure IsoZero (G : Grades C) (X Y : C) where
  iso : X ≅ Y
  hom : iso.hom∈G.part _ _ 0
  inv : iso.inv∈G.part _ _ 0

variable {G : Grades C}
def IsoZero.symm (e : IsoZero G X Y) : IsoZero G Y X := ⟨e.iso.symm,e.inv,e.hom⟩

private theorem compose_zero {P Q R : C} {a : P⟶Q} {b : Q⟶R}
    (ha : a∈G.part _ _ 0) (hb : b∈G.part _ _ 0) : a≫b∈G.part _ _ 0 := by
  simpa only [add_zero] using G.comp_mem 0 0 a b ha hb

private theorem movegraded (e : IsoZero G X Y) (f : IsoZero G W V) (c : O)
    (h : c∈composites (O:=O) G X W) : c∈composites (O:=O) G Y V := by
  obtain ⟨a,b,ha,hb,pair⟩:=h
  exact ⟨e.iso.inv≫a≫f.iso.hom,f.iso.inv≫b≫e.iso.hom,
    compose_zero e.inv (compose_zero ha f.hom),compose_zero f.inv (compose_zero hb e.hom),
    transport_comp e.iso f.iso a b c pair⟩

theorem graded_conjugate (e : IsoZero G X Y) (f : IsoZero G W V) :
    composites (O:=O) G X W=composites (O:=O) G Y V := by
  ext c
  exact ⟨movegraded e f c,movegraded e.symm f.symm c⟩

theorem IsoZero.idempotents {X Y : C} (e : IsoZero G X Y)
    (test : ∀b : End Y,b∈G.part _ _ 0 → b*b=b → b=0 ∨ b=1)
    (a : End X) (ha : a∈G.part _ _ 0) (square : a*a=a) : a=0 ∨ a=1 := by
  let b : End Y:=e.iso.inv≫a≫e.iso.hom
  have homogeneous : b∈G.part _ _ 0 := compose_zero e.inv (compose_zero ha e.hom)
  have prod : b*b=b := by
    change (e.iso.inv≫a≫e.iso.hom)≫(e.iso.inv≫a≫e.iso.hom)=_
    have id : a≫a=a := square
    simp only [Category.assoc,Iso.hom_inv_id_assoc]
    rw [←Category.assoc a,id]
  have back : e.iso.hom≫b≫e.iso.inv=a := by simp [b]
  rcases test b homogeneous prod with z|u
  · exact Or.inl (by rw [←back,z];simp)
  · exact Or.inr (by rw [←back,u];simp)

end MuThree.Application.FlagIdealRoute
