import Applications.FlagIntegralGeometry

/-! Preserve the lower-object negative-Hom vanishing through successive
flag-bundle pullbacks, via the uniform graded Leray–Hirsch decomposition.
The second flag does not require an independently asserted vanishing on
its input object. -/
noncomputable section
namespace MuThree.Application.FlagRefinedIdeals
open CategoryTheory FlagPullback FlagIdealRoute FlagIntegralGeometry
variable {O C D : Type} [CommRing O] [Category.{0} C] [Category.{0} D] [Preadditive C] [Preadditive D]
  [Linear O C] [Linear O D]
  (G : Grades C) (H : Grades D) (F : C⥤D) [F.Additive] [F.Linear O]

def Negative (G : Grades C) (X : C) :=
  ∀d : ℤ,d<0 → ∀a : End X,a∈G.part X X d → a=0

/-- All homogeneous degrees of the ordinary integral flag-bundle formula,
in the same tautological basis. -/
structure FlagBundle extends LerayHirsch G H F where
  homogeneous {X Y : C} (t : ℤ) (u : F.obj X⟶F.obj Y) (h : u∈H.part _ _ t) :
    ∃a : Fin (N+1) → (X⟶Y), (∀j,a j∈G.part X Y (t-degree j)) ∧
      u=∑j,F.map (a j)≫(classMap j).app Y

theorem vanishing (P : FlagBundle G H F) (X : C) (h : Negative G X) : Negative H (F.obj X) := by
  intro d lt a hom
  obtain ⟨coef,grade,eqn⟩:=P.homogeneous d a hom
  have zero (j) : coef j=0 := h _ (by have := P.degree j;omega) _ (grade j)
  simp [eqn,zero]

theorem conjugate {C : Type} [Category.{0} C] [Preadditive C] (G : Grades C) {X Y : C}
    (e : IsoZero G X Y) (y : Negative G Y) : Negative G X := by
  intro d lt a ha
  let b:=e.iso.inv≫a≫e.iso.hom
  have mem : b∈G.part _ _ d := by
    have tail:=G.comp_mem d 0 a e.iso.hom ha e.hom
    rw [add_zero] at tail
    simpa only [zero_add] using G.comp_mem 0 d e.iso.inv _ e.inv tail
  have zero:=y _ lt _ mem
  have recover:=congrArg (fun q : End Y=>e.iso.hom≫q≫e.iso.inv) zero
  simpa [b] using recover

/-- A single bundle in a chain, before supplying any vanishing. -/
structure Edge (P Q : Objects O) where
  src : DegreeZero (O:=O) G P.lower P.upper
  dst : DegreeZero (O:=O) H Q.lower Q.upper
  proof : FlagBundle G H F
  low : IsoZero H (dst.embed.obj Q.lower) (F.obj (src.embed.obj P.lower))
  high : IsoZero H (dst.embed.obj Q.upper) (F.obj (src.embed.obj P.upper))

variable {G H F}
def Edge.refinement {P Q : Objects O} (E : Edge G H F P Q) (neg : Negative G (E.src.embed.obj P.lower)) :
    Refinement P Q where
  C:=C;D:=D;srcGrade:=G;dstGrade:=H;src:=E.src;dst:=E.dst
  pull:=F;flagFormula:=E.proof.toLerayHirsch;lower:=E.low;upper:=E.high;negative:=neg

theorem Edge.down {P Q : Objects O} (E : Edge G H F P Q) (neg : Negative G (E.src.embed.obj P.lower)) :
    Negative H (E.dst.embed.obj Q.lower) :=
  conjugate _ E.low (vanishing _ _ _ E.proof _ neg)

end MuThree.Application.FlagRefinedIdeals
