import Applications.FlagPhysicalFamily
import Applications.FlagSplitCharacters

/-! Character comparison on the whole web basis in a splitting modular
system. The reduction, rationalization and ordinary coefficient extension
are functors, and two lifts of the same residue projective are isomorphic
over the complete DVR. The ordinary character equality used for the
physical pair follows from these object identifications. -/
noncomputable section
namespace MuThree.Application.FlagWebLattice
open CategoryTheory Limits Idempotents FlagPhysicalFamily FlagPhysicalCut FlagWeightTheory
open FlagOrderMultiplicity MuThree.FlagLabels
noncomputable local instance labelDec {r : ℕ} {ν : List ℕ} : DecidableEq (Label r ν) := Classical.decEq _

/-- The complex signed web basis, the signed Russell depth convention,
and ordinary coefficient extension from the rational graded category.
MPT's canonical occurrence is taken over the complex numbers. -/
structure ComplexBasis (bs : List Bool) where
  C : Type
  [cat : Category.{0} C]
  [add : Preadditive C]
  [bip : HasFiniteBiproducts C]
  [lin : Linear ℚ C]
  E : Type
  [catE : Category.{0} E]
  [addE : Preadditive E]
  [bipE : HasFiniteBiproducts E]
  [linE : Linear ℂ E]
  extension : Karoubi C ⥤ Karoubi E
  [addExt : extension.Additive]
  homBaseChange : FlagSplitCharacters.Comparison ℂ extension
  P : Ordinary (Label bs.length (weights bs)) E
  Other : Type
  object : Option Other→C
  complexObject : Option Other→Karoubi E
  evaluate (v) : extension.obj ((toKaroubi C).obj (object v)) ≅ complexObject v
  dual : Other→DualDrawing
  name : Option Other→Label bs.length (weights bs)
  injective : Function.Injective name
  mpt (v) : 0<P.char (complexObject v) (name v) 0
  russell (v) : (name v).val.cols=FlagMatchingTable.tableau bs.length (FlagMatchingTable.negative bs)
    ((v.elim (cups bs.length) dual).distance)
attribute [instance] ComplexBasis.cat ComplexBasis.add ComplexBasis.bip ComplexBasis.lin
  ComplexBasis.catE ComplexBasis.addE ComplexBasis.bipE ComplexBasis.linE ComplexBasis.addExt

def ComplexBasis.crystal {bs} (Z : ComplexBasis bs) : Crystal bs :=
  FlagSplitCharacters.crystal ℂ Z.extension Z.homBaseChange Z.P Z.object Z.complexObject
    Z.evaluate Z.dual Z.name Z.injective Z.mpt Z.russell

/-- Standard comparison for projectives over a complete splitting
valuation ring. Its two scalar changes and the rational-to-generic
extension all act on whole categories, independently of any web. -/
structure System {bs : List Bool} (Q : Crystal bs) {A : Type} [Category.{0} A]
    [Preadditive A] [HasFiniteBiproducts A] (brauer : Brauer (Label bs.length (weights bs)) A) where
  O : Type
  [catO : Category.{0} O]
  K : Type
  [catK : Category.{0} K]
  reduce : O ⥤ Karoubi A
  generic : O ⥤ K
  extend : Karoubi Q.C ⥤ K
  character : K → Label bs.length (weights bs) → ℤ → ℕ
  iso (X Y : K) (h : X≅Y) : character X=character Y
  ordinary (X : Karoubi Q.C) : character (extend.obj X)=Q.char.char X
  lift : Karoubi A→O
  section_ (x) : reduce.obj (lift x)≅x
  unique (x y : O) (h : reduce.obj x≅reduce.obj y) : Nonempty (x≅y)
  brauerCharacter (x) : brauer.char x=character (generic.obj (lift x))
attribute [instance] System.catK System.catO

variable {bs : List Bool} {Q : Crystal bs} {A : Type} [Category.{0} A] [Preadditive A]
  [HasFiniteBiproducts A] {brauer : Brauer (Label bs.length (weights bs)) A}

structure Webs (U : System Q brauer) (modular : Option Q.Other→Karoubi A) where
  integral : Option Q.Other→U.O
  special (v) : U.reduce.obj (integral v)≅modular v
  ordinary (v) : U.generic.obj (integral v)≅U.extend.obj ((toKaroubi Q.C).obj (Q.object v))

theorem object (U : System Q brauer) (o : U.O) (x : Karoubi Q.C) (xp : Karoubi A)
    (spec : U.reduce.obj o≅xp) (gen : U.generic.obj o≅U.extend.obj x) :
    brauer.char xp=Q.char.char x := by
  obtain ⟨e⟩:=U.unique (U.lift xp) o (U.section_ _ ≪≫ spec.symm)
  exact (U.brauerCharacter _).trans ((U.iso _ _ (U.generic.mapIso e ≪≫ gen)).trans (U.ordinary _))

theorem stable (U : System Q brauer) {modular} (W : Webs U modular) (v) :
    brauer.char (modular v)=Q.char.char ((toKaroubi Q.C).obj (Q.object v)) :=
  object U (W.integral v) _ _ (W.special v) (W.ordinary v)

end MuThree.Application.FlagWebLattice
