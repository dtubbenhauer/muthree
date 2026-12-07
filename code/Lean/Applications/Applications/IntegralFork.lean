import Applications.OrdinaryFoamOrder
import MuThree.OrdinaryForkSites
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Integral preservation under positive forking, §3F. A reflected fork is
a digon, with its two old shifted strand summands. Compress regrafted
morphisms between the same two integral summands. Naturality of the
local digon splitting gives back the old morphism. An index of the new
morphism therefore divides an integral unit, while the graded sum of the
two shifted old summands determines its rank without any modular argument.
-/
noncomputable section
namespace MuThree.Application.IntegralFork
open CategoryTheory CategoryTheory.Limits
open MuThree.MixedHom BinaryGeometry.Pairing BinaryGeometry.IntegerPairings
open MuThree.Ladder.Axial.Indexed

universe v u
variable {C:Type u} [Category.{v} C] [Preadditive C]

/-- A single planar fork and its reflected fork, written in ordinary
Hom coordinates. The two maps to the doubled target are the inclusion
and projection of the same summand in the integral digon decomposition.
The sliding identity is its naturality for every old morphism. -/
structure Side (P Q:Presentation) (C:Type u) [Category.{v} C] [Preadditive C] where
  X : C
  Y : C
  doubledX : C
  doubledY : C
  original : State P→(X⟶Y)
  recover : (X⟶Y)→State P
  recover_original (x) : recover (original x)=x
  recover_smul (z:ℤ) (x:X⟶Y) : recover (z • x)=scale P z (recover x)
  attach : State P→State Q
  reflected : State Q→(doubledX⟶doubledY)
  linear (z:ℤ) (x:State Q) : reflected (scale Q z x)=z • reflected x
  sectionX : X⟶doubledX
  sectionY : Y⟶doubledY
  projectY : doubledY⟶Y
  selected : sectionY≫projectY=𝟙 Y
  natural (x:State P) : sectionX≫reflected (attach x)=original x≫sectionY

def compress {P Q:Presentation} (F:Side P Q C) (y:State Q) :=
  F.recover ((F.sectionX≫F.reflected y)≫F.projectY)

theorem compression {P Q:Presentation} (F:Side P Q C) (x:State P) : compress F (F.attach x)=x := by
  simp only [compress,F.natural,Category.assoc,F.selected,Category.comp_id,F.recover_original]

theorem compression_linear {P Q:Presentation} (F:Side P Q C) (k:ℤ) (x:State Q) :
    compress F (scale Q k x)=scale P k (compress F x) := by
  simp only [compress,F.linear,Preadditive.comp_zsmul,Preadditive.zsmul_comp,F.recover_smul]

theorem primitive {P Q:Presentation} (F:Side P Q C) (a:MixedHom.Basis P 1) (b:MixedHom.Basis Q 1)
    (x:State P) (gen:Generates P x) : (index Q b (F.attach x)).natAbs=1 := by
  let k:=index Q b (F.attach x)
  obtain ⟨m,hm⟩:=gen (basisVector P a)
  have back:=congrArg (compress F) (factor_basis Q b (F.attach x))
  change compress F (F.attach x)=compress F (scale Q k _) at back
  rw [compression,compression_linear] at back
  let y:=compress F (basisVector Q b)
  change x=scale P k y at back
  have one:=congrArg (fun v=>a.coord v 0) hm
  rw [back] at one
  simp only [basisVector,a.coordinates,a.scalar] at one
  have unit:k∣(1:ℤ):=⟨m*(a.coord y 0),by calc
    1=m*(k*(a.coord y 0)):=one
    _=k*(m*(a.coord y 0)):=by ring⟩
  exact Int.isUnit_iff_natAbs_eq.mp (isUnit_of_dvd_one unit)

structure Stage where
  pair : IntegralPair
  rank : ℤ→ℕ
  upper : MixedHom.Basis pair.inclusion (rank 0)
  lower : MixedHom.Basis pair.projection (rank 0)

structure Layer (A B:Stage) (C:Type u) [Category.{v} C] [Preadditive C] where
  up : Side A.pair.inclusion B.pair.inclusion C
  down : Side A.pair.projection B.pair.projection C
  planar (p i) : B.pair.scalar (down.attach p) (up.attach i)=A.pair.scalar p i
  shifted (d:ℤ) : (Fin (B.rank d)→ℤ) ≃ₗ[ℤ] ((Fin (A.rank d)→ℤ)×(Fin (A.rank (d-2))→ℤ))

theorem normalized {A B:Stage} (L:Layer A B C) (d:ℤ) : B.rank d=A.rank d+A.rank (d-2) := by
  simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,Module.finrank_prod] using (L.shifted d).finrank_eq

def Lowest (S:Stage) := S.rank 0=1 ∧ ∀d<0,S.rank d=0

theorem preserved {A B:Stage} (L:Layer A B C) (low:Lowest A) : Lowest B := by
  constructor
  · rw [normalized L,low.1,low.2 _ (by decide)]
  · intro d neg;rw [normalized L,low.2 d neg,low.2 _ (by omega)]

private def upperOne (S:Stage) (h:Lowest S) : MixedHom.Basis S.pair.inclusion 1:=h.1 ▸ S.upper
private def lowerOne (S:Stage) (h:Lowest S) : MixedHom.Basis S.pair.projection 1:=h.1 ▸ S.lower

theorem single {A B:Stage} (L:Layer A B C) (low:Lowest A)
    {i:State A.pair.inclusion} {p:State A.pair.projection} {n:ℕ} (ok:FullAt A.pair i p n) :
    Lowest B ∧ FullAt B.pair (L.up.attach i) (L.down.attach p) n := by
  have new:=preserved L low
  refine ⟨new,full_of_indices _ (upperOne B new) (lowerOne B new) _ _ _ ?_ ?_ ?_⟩
  · exact primitive L.up (upperOne A low) _ i ok.1
  · exact primitive L.down (lowerOne A low) _ p ok.2.1
  · rw [L.planar];exact ok.2.2.1

/-- An integrally interpreted diagram after grafting exactly the retained
finite set of negative arc ends. A layer uses one new boundary end only. -/
structure Family (A:Type) (C:Type u) [Category.{v} C] [Preadditive C] [DecidableEq A] where
  state : Finset A→Stage
  add (s:Finset A) (a:A) : a∉s → Layer (state s) (state (insert a s)) C

inductive Extended {A:Type} [DecidableEq A] (F:Family A C)
    (i:State (F.state ∅).pair.inclusion) (p:State (F.state ∅).pair.projection) :
    (s:Finset A)→State (F.state s).pair.inclusion→State (F.state s).pair.projection→Prop
  | empty : Extended F i p ∅ i p
  | add {s u v} (old:Extended F i p s u v) (a:A) (fresh:a∉s) :
    Extended F i p (insert a s) ((F.add s a fresh).up.attach u) ((F.add s a fresh).down.attach v)

theorem all_forks {A:Type} [DecidableEq A] (F:Family A C) {i p n}
    (low:Lowest (F.state ∅)) (ok:FullAt (F.state ∅).pair i p n) (s:Finset A) :
    Lowest (F.state s) ∧ ∃x y,Extended F i p s x y ∧ FullAt (F.state s).pair x y n := by
  induction s using Finset.induction with
  | empty=>exact ⟨low,i,p,.empty,ok⟩
  | @insert a s fresh ih=>
    obtain ⟨small,x,y,built,pair⟩:=ih
    obtain ⟨big,large⟩:=single (F.add s a fresh) small pair
    exact ⟨big,_,_,.add built a fresh,large⟩

end MuThree.Application.IntegralFork
