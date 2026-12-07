import Applications.FlagSelectedWeb
import Applications.FlagArbitraryCut
import Mathlib.CategoryTheory.Idempotents.Basic

/-! Identify the actual unshifted *integral* summand used in 4F.1.
An occurrence somewhere in the lift of W does not by itself identify its
shift. The full graded character of W and of the selected modular
summand give that shift, before transferring its integral ideal. -/
noncomputable section
namespace MuThree.Application.FlagSelectedLift
open CategoryTheory Limits FlagTransfer FlagMultiplicity FlagMissingMatching
open MuThree.MixedHom MuThree.BinaryGeometry.Pairing
open scoped BigOperators

variable {I C : Type} [DecidableEq I] [Category.{0} C] [Preadditive C]

def decomposition {W : C} (S : Split I W) [HasFiniteBiproducts C] : W ≅ ⨁S.object where
  hom:=biproduct.lift S.pr
  inv:=biproduct.desc S.inc
  hom_inv_id:=by rw [biproduct.lift_desc];exact S.total
  inv_hom_id:=by
    apply biproduct.hom_ext
    intro j
    apply biproduct.hom_ext'
    intro k
    by_cases equal : k=j
    · subst j;simp [S.diag]
    · simp [S.off _ _ equal,biproduct.ι_π_ne _ equal]

theorem no_shift {W R : C} (S : Split I W) (x : I) (H : FlagMissingMatching.Labels S R x)
    (i : Fin S.N) (label : S.label i=x) : S.shift i=0 := by
  rcases lt_trichotomy (S.shift i) 0 with lt|eq|gt
  · have z:=H.negativeInc i label lt (S.inc i)
    exact False.elim ((H.shiftedId i label) (by rw [←S.diag,z,zero_comp]))
  · exact eq
  · have z:=H.negativePr i label gt (S.pr i)
    exact False.elim ((H.shiftedId i label) (by rw [←S.diag,z,comp_zero]))

variable {G : Type} [Category.{0} G] [Preadditive G] [HasFiniteBiproducts G]

theorem whole_character {K : Type} [Field K] [CharZero K] [Linear K G] (A : Characters I C G)
    {F : IntegralPair} {i j n} (full : FullAt F i j n) (pos : 0<n)
    (W R : C) (fib : Fibre K F (A.generic.obj W) (A.generic.obj R))
    (alive : 𝟙 (A.generic.obj R)≠0) (schur : ∀a : End (A.generic.obj R),∃k : K,a=k • 𝟙 _)
    (S : Split I (A.generic.obj W)) (x : I) (H : FlagMissingMatching.Labels S (A.generic.obj R) x)
    (ordinary : ∀a,S.object a ≅ A.IC (S.label a) (S.shift a)) (d : ℤ) :
    A.count (A.generic.obj W) x d=one d := by
  obtain ⟨t,ht,unique⟩:=generic_unique fib full pos alive schur S x H
  rw [A.iso _ _ (decomposition S),A.sum,Finset.sum_eq_single t]
  · rw [A.iso _ _ (ordinary t),A.basis,ht,no_shift S x H t ht]
    change (if x=x ∧ (0:ℤ)=d then 1 else 0)=(Finsupp.single 0 1 : Laurent) d
    rw [Finsupp.single_apply];simp
  · intro u _ diff
    rw [A.iso _ _ (ordinary u),A.basis]
    exact if_neg (fun h=>diff (unique u h.1))
  · simp

/-- A lifted Krull--Schmidt decomposition at the complete valuation ring.
The normalized indecomposables and shifts occur as actual biproduct
objects, and scalar extension reads their genuine shifted characters. -/
structure Integral [HasFiniteBiproducts C] (A : Characters I C G) (W : C) (S : Decomposition I)
    {E : Type} [Category.{0} E] [Preadditive E] {V : E} (M : Split I V) where
  shift : ℤ→C⥤C
  zero : shift 0 ≅ 𝟭 C
  lifts : W ≅ ⨁fun i=>(shift (M.shift i)).obj (A.parity (M.label i))
  character (j x : I) (s d : ℤ) : A.count (A.generic.obj ((shift s).obj (A.parity j))) x d=S.coeff j x (d-s)

variable [HasFiniteBiproducts C]
theorem integral_retract (A : Characters I C G) [A.generic.Additive] (W : C) (P : Decomposition I)
    {E : Type} [Category.{0} E] [Preadditive E] {V : E} (M : Split I V) (L : Integral A W P M)
    (x : I) (b : Fin M.N) (normalized : P.coeff (M.label b) x=one)
    (character : ∀d,A.count (A.generic.obj W) x d=one d) :
    M.shift b=0 ∧ ∃i : A.parity (M.label b)⟶W,∃p : W⟶A.parity (M.label b),i≫p=𝟙 _ := by
  let piece:=fun j : Fin M.N=>(L.shift (M.shift j)).obj (A.parity (M.label j))
  have total:=character (M.shift b)
  let e:=A.generic.mapIso L.lifts ≪≫ A.generic.mapBiproduct piece
  rw [A.iso _ _ e,A.sum] at total
  have atb : A.count ((A.generic.obj ∘ piece) b) x (M.shift b)=1 := by
    change A.count (A.generic.obj ((L.shift (M.shift b)).obj (A.parity (M.label b)))) _ _=_
    rw [L.character,sub_self,normalized];exact Finsupp.single_eq_same
  have le:=Finset.single_le_sum (f:=fun i=>A.count ((A.generic.obj∘piece) i) x (M.shift b)) (fun _ _=>Nat.zero_le _) (Finset.mem_univ b)
  change A.count ((A.generic.obj∘piece) b) x (M.shift b) ≤ ∑j,A.count ((A.generic.obj∘piece) j) x (M.shift b) at le
  rw [atb,total] at le
  have unshifted : M.shift b=0 := by
    by_contra diff
    change 1≤(Finsupp.single 0 1 : Laurent) (M.shift b) at le
    rw [Finsupp.single_eq_of_ne (Ne.symm diff)] at le;omega
  let matchIso : piece b ≅ A.parity (M.label b) := by
    change (L.shift (M.shift b)).obj _ ≅ _
    rw [unshifted];exact L.zero.app _
  exact ⟨unshifted,matchIso.inv≫biproduct.ι piece b≫L.lifts.inv,
    L.lifts.hom≫biproduct.π piece b≫matchIso.hom,by simp⟩

/-- Split the genuine complementary idempotent in the integral Karoubi
category. Together with the preceding theorem this provides every map
and splitting law needed by FlagRetained.web. -/
theorem complement [IsIdempotentComplete C] {M W : C} (i : M⟶W) (p : W⟶M) (ret : i≫p=𝟙 M) :
    ∃Z : C,∃s : Z⟶W,∃q : W⟶Z,p≫i+q≫s=𝟙 W ∧ i≫q=0 ∧ s≫q=𝟙 Z := by
  let e : End W:=𝟙 W-p≫i
  have sq : e≫e=e := by
    simp only [e,Preadditive.sub_comp,Preadditive.comp_sub,Category.id_comp,Category.comp_id,Category.assoc]
    rw [←Category.assoc i,ret,Category.id_comp];abel
  obtain ⟨Z,s,q,z,eqn⟩:=IsIdempotentComplete.idempotents_split W e sq
  have off : i≫q=0 := by
    have h : i≫e=0 := by simp [e,Preadditive.comp_sub,←Category.assoc i,ret]
    calc
      i≫q = i≫(q≫s)≫q := by simp [Category.assoc,z]
      _ = 0 := by rw [eqn,←Category.assoc,h,zero_comp]
  refine ⟨Z,s,q,?_,off,z⟩
  rw [eqn]; dsimp [e];abel

end MuThree.Application.FlagSelectedLift
