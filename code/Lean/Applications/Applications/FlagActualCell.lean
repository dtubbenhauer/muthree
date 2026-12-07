import Applications.FlagOpenMatrix

/-! The matrix and its bases at a Schubert cell are constructed from the
adjunctions and ordinary cohomology of the actual lower stratum. No matrix,
rank, elementary divisor or agreement of its entries with a separately
computed local map is supplied. -/
noncomputable section
namespace MuThree.Application.FlagActualCell
open CategoryTheory Limits FlagTransfer FlagIntegralGeometry FlagGeomBranches FlagLocalGeneric
open FlagClosedAdjunction FlagPointSections FlagAdjunction SchubertLocal

variable {p D : ℕ} [Fact p.Prime] {V : Type} [Category.{0} V]
  (B : Fibres D p V) (x w : Equiv.Perm (Fin D))
  {G : Type} [Category.{0} G] [Preadditive G] [HasFiniteBiproducts G]
  (A : Characters (Equiv.Perm (Fin D)) V G)

structure Theory where
  cell : Type
  opened : Type
  gen : Type
  [c : Category.{0} cell]
  [y : Category.{0} opened]
  [g : Category.{0} gen]
  [ca : Preadditive cell]
  [ya : Preadditive opened]
  [ga : Preadditive gen]
  [cb : HasFiniteBiproducts cell]
  [gb : HasFiniteBiproducts gen]
  [cl : Linear ℤ_[p] cell]
  [yl : Linear ℤ_[p] opened]
  [gl : Linear ℚ_[p] gen]
  push : cell⥤opened
  [full : push.Full]
  [faithful : push.Faithful]
  [additive : push.Additive]
  [linear : push.Linear ℤ_[p]]
  bang : opened⥤cell
  star : opened⥤cell
  R : push⊣bang
  L : star⊣push
  constant : ℤ→cell
  upper : opened
  split : Pieces constant (bang.obj upper) (star.obj upper)
  h0 : HZero ℤ_[p] (constant 0)
  lowerExt (a b : ℤ) (h : b<a) (f : constant a⟶constant b) : f=0
  point : cell⥤ModuleCat.{0} ℤ_[p]
  [pointAdd : point.Additive]
  [pointLin : point.Linear ℤ_[p]]
  middle : Point point constant
  base : FlagOpenMatrix.Restriction B x w point (localMap push bang star R L upper)
  rational : opened⥤gen
  scalar (c : ℤ_[p]) : rational.map (c • 𝟙 (push.obj (constant 0)))=(algebraMap ℤ_[p] ℚ_[p] c) • 𝟙 _
  openIC : OpenIC (k:=ℚ_[p]) A x (rational.obj (push.obj (constant 0)))
  change : rational.obj upper ≅ openIC.restrict.obj (A.generic.obj (A.parity w))
attribute [instance] Theory.c Theory.y Theory.g Theory.ca Theory.ya Theory.ga Theory.cb Theory.gb Theory.cl Theory.yl Theory.gl
  Theory.full Theory.faithful Theory.additive Theory.linear Theory.pointAdd Theory.pointLin

variable {B x w A}
def objects (H : Theory B x w A) : Objects (ℤ_[p]) :=
  ⟨H.opened,H.push.obj (H.constant 0),H.upper⟩

def matrix (H : Theory B x w A) {n : ℕ} (hn : n≠0)
    (ideal : (objects H).ideal=Ideal.span {(n : ℤ_[p])})
    (occurs : coeff A w x 0=1) : ParityMatrix B x w n := by
  let δ:=localMap H.push H.bang H.star H.R H.L H.upper
  let h:=FlagOpenMatrix.middleCoordinates B x w H.point H.middle δ H.split H.h0 H.base
  let c:=FlagClosedAdjunction.cell H.push H.bang H.star H.R H.L H.upper H.split H.h0 H.lowerExt
  have closed : LocalForm.entryIdeal h.M=Ideal.span {(n : ℤ_[p])} := (cell_ideal h.M c).symm.trans ideal
  have upper:=rank_le h.M c (algebraMap ℤ_[p] ℚ_[p]) H.rational H.scalar
    (generic_at_cell A x w _ _ H.openIC H.change occurs)
  have lower:=positive_of_ideal p h.M hn closed
  exact ⟨h.rows,h.cols,h.M,h.source,h.target,h.actual,Nat.le_antisymm upper (Nat.succ_le_of_lt lower),
    (LocalForm.composite_ideal _).trans closed⟩

end MuThree.Application.FlagActualCell
