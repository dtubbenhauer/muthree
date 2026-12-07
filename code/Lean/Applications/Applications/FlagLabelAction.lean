import Applications.FlagCoverLifts
import Applications.FlagRelativeShift

/-! The rectangular surviving Dynkin labels are the image of the §4C.2
embedding. The integral image of each cover is normalized through its
actual residue head. The rational images are identified in the category
of graded modules by their ordinary simple heads. -/
noncomputable section
namespace MuThree.Application.FlagLabelAction
open CategoryTheory Limits FlagTransfer FlagRelativeShift FlagCoverLifts
variable {I J C G D L : Type} [DecidableEq I] [DecidableEq J] [Category.{0} C] [Category.{0} G]
  [Preadditive G] [HasFiniteBiproducts G] [Category.{0} D] [Category.{0} L]
  [Preadditive L] [HasFiniteBiproducts L]
  (A : Characters I C G) (B : Characters J D L) (name : J↪I)

def lookup (name : J↪I) (i : I) : Option J := by
  classical
  exact if h : ∃j,name j=i then some h.choose else none

theorem lookup_some (name : J↪I) (i : I) (j : J) : lookup name i=some j ↔ name j=i := by
  classical
  unfold lookup;split_ifs with h
  · constructor
    · intro e;exact (Option.some.inj e) ▸ h.choose_spec
    · intro e;exact congrArg some (name.injective (h.choose_spec.trans e.symm))
  · simp only [reduceCtorEq,false_iff];exact fun e=>h ⟨j,e⟩

/-- The ordinary graded-module quotient left adjoint to exact inflation.
Its unit is the quotient map onto P/JP for every module. -/
structure Quotient (E : Type) [Category.{0} E] where
  ambient : Type
  [cat : Category.{0} ambient]
  [abelian : Abelian ambient]
  quotient : ambient⥤E
  inflate : E⥤ambient
  [preserve : inflate.PreservesEpimorphisms]
  [reflect : inflate.ReflectsEpimorphisms]
  adj : quotient⊣inflate
  onto (P : ambient) : Epi (adj.unit.app P)
attribute [instance] Quotient.cat Quotient.abelian Quotient.preserve Quotient.reflect

/-- Identify the displayed object with the quotient of an original
projective cover. Its essentiality after quotient is derived. -/
structure ProjectiveImage {E : Type} [Category.{0} E] (Q : Quotient E) (Y S : E) where
  original : Q.ambient
  head : Cover original (Q.inflate.obj S)
  image : Q.quotient.obj original ≅ Y

def moveCover {E : Type} [Category.{0} E] {X Y S : E} (e : X≅Y) (h : Cover X S) : Cover Y S := by
  letI : Projective X:=h.projective
  letI : Epi h.head:=h.epi
  refine {head:=e.inv≫h.head,projective:=Projective.of_iso e h.projective,essential:=?_}
  intro Z f hf
  letI : Epi ((f≫e.inv)≫h.head):=by simpa only [Category.assoc] using hf
  letI : Epi (f≫e.inv):=h.essential _ inferInstance
  haveI : Epi ((f≫e.inv)≫e.hom):=inferInstance
  simpa using this

def ProjectiveImage.cover {E : Type} [Category.{0} E] {Q : Quotient E} {Y S : E}
    (P : ProjectiveImage Q Y S) : Cover Y S := by
  letI:=Q.onto P.original
  exact moveCover P.image (Cover.quotient Q.quotient Q.inflate Q.adj P.head)

/-- References to the whole module categories are necessary: a simple
head of a graded projective generally lies outside the projective category. -/
structure Model where
  integral : C⥤D
  generic : G⥤L
  [additive : generic.Additive]
  square : integral ⋙ B.generic ≅ A.generic ⋙ generic
  intShift : ℤ→D⥤D
  genShift : ℤ→L⥤L
  changeShift (t) : intShift t ⋙ B.generic ≅ B.generic ⋙ genShift t
  shiftCount (t) (P : L) (i d) : B.count ((genShift t).obj P) i d=B.count P i (d-t)
  ordinaryDegree : I→ℤ
  integralDegree : I→ℤ
  residue : Type
  modules : Type
  [resCat : Category.{0} residue]
  [modCat : Category.{0} modules]
  reduce : D⥤residue
  [redFull : reduce.Full]
  reflect {X Y : D} (f : X⟶Y) : IsIso (reduce.map f) → IsIso f
  underlying : L⥤modules
  [embedFull : underlying.Full]
  [embedFaithful : underlying.Faithful]
  residueSimple : J → ℤ → residue
  simple : J → ℤ → modules
  reduction (j t) : Cover (reduce.obj ((intShift t).obj (B.parity j))) (residueSimple j t)
  ordinary (j t) : Cover (underlying.obj (B.IC j t)) (simple j t)
  residueQuotient : Quotient residue
  genericQuotient : Quotient modules
  quotientReduction (j) : ProjectiveImage residueQuotient (reduce.obj (integral.obj (A.parity (name j)))) (residueSimple j (integralDegree (name j)))
  quotientOrdinary (j d) : ProjectiveImage genericQuotient (underlying.obj (generic.obj (A.IC (name j) d))) (simple j (d+ordinaryDegree (name j)))
  killed (i) (h : i∉Set.range name) (d) : IsZero (generic.obj (A.IC i d))
attribute [instance] Model.additive Model.resCat Model.modCat Model.redFull Model.embedFull Model.embedFaithful

variable {A B name}
def action (F : Model A B name) : Action A B where
  integral:=F.integral
  generic:=F.generic
  additive:=F.additive
  square:=F.square
  intShift:=F.intShift
  genShift:=F.genShift
  changeShift:=F.changeShift
  shiftCount:=F.shiftCount
  label:=lookup name
  injective a b j ha hb:=((lookup_some name a j).mp ha).symm.trans ((lookup_some name b j).mp hb)
  ordinaryDegree:=F.ordinaryDegree
  integralDegree:=F.integralDegree
  modular i j eqn:=by
    obtain rfl: name j=i := (lookup_some name i j).mp eqn
    let lift : Over (F.integral.obj (A.parity (name j))) ((F.intShift (F.integralDegree (name j))).obj (B.parity j)) :=
      ⟨F.residue,F.reduce,F.reflect,F.residueSimple j _,(F.quotientReduction j).cover,F.reduction _ _⟩
    exact lift.iso
  rational i j eqn d:=by
    obtain rfl : name j=i := (lookup_some name i j).mp eqn
    exact F.underlying.preimageIso ((F.quotientOrdinary j d).cover.iso (F.ordinary _ _))
  killed i dead d:=F.killed i (by
    rintro ⟨j,rfl⟩
    rw [(lookup_some name _ j).mpr rfl] at dead
    contradiction) d

theorem survivor (F : Model A B name) (j : J) : (action F).label (name j)=some j :=
  (lookup_some name _ _).mpr rfl

end MuThree.Application.FlagLabelAction
