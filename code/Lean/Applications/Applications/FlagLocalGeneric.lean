import Applications.FlagAdjunction
import Applications.FlagCell
import Applications.FlagTransfer
import Mathlib.Tactic

/-! Generic rank of the middle local form in 4F.1, computed from the
actual rational decomposition of the parity extension on the open set Y.
The closed-cell simple appears once and unshifted. An unrelated simple or
a nonzero shift gives a vanishing composite by the perverse t-structure. -/
noncomputable section
namespace MuThree.Application.FlagLocalGeneric
open CategoryTheory Limits FlagAdjunction LocalForm
open scoped BigOperators

variable {O C D : Type} [CommRing O] [Category.{0} C] [Category.{0} D]
  [Preadditive C] [Preadditive D] [Linear O C] [Linear O D] {m n : ℕ}
  {S : ℤ→C} {X W : D} (M : Matrix (Fin m) (Fin n) O) (A : Cell S X W M)

def inBasis (j : Fin n) : X⟶W := A.adjIn.symm (fun k=>match k with
  | .inl l => if l=j then 𝟙 _ else 0
  | .inr _ => 0)

def outBasis (i : Fin m) : W⟶X := A.adjOut.symm (fun k=>match k with
  | .inl l => if l=i then 𝟙 _ else 0
  | .inr _ => 0)

theorem basis_pair (i : Fin m) (j : Fin n) :
    inBasis M A j ≫ outBasis M A i=M i j • 𝟙 X := by
  apply A.closedEnd.injective
  rw [A.compose,map_smul,A.closed_id]
  simp only [inBasis,outBasis,Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single (.inl i),Finset.sum_eq_single (.inl j)]
  · simp [A.middle]
  · intro b _ ne
    cases b with
    | inr k => simp
    | inl k => simp [show k≠j from fun eq=>ne (congrArg Sum.inl eq)]
  · simp
  · intro b _ ne
    cases b with
    | inr k => simp
    | inl k => simp [show k≠i from fun eq=>ne (congrArg Sum.inl eq)]
  · simp

variable {K E : Type} [Field K] [Category.{0} E] [Preadditive E] [Linear K E] [HasFiniteBiproducts E]

/-- The diagonal on the normalized closed-cell IC is the ground field.
The other shifted simples allow no copy of the closed-cell simple. This
last property follows if one direction of maps vanishes, as it does by
negative-Ext vanishing and orthogonality of distinct perverse simples. -/
structure Generic (T V : E) where
  N : ℕ
  piece : Fin N→E
  split : V ≅ ⨁piece
  only : Fin N
  matchCell : piece only ≅ T
  disjoint (j : Fin N) (ne : j≠only) :
    (∀a : T⟶piece j,a=0) ∨ (∀b : piece j⟶T,b=0)
  schur (a : End T) : ∃c : K,a=c • 𝟙 T
  nonzero : 𝟙 T≠0

private theorem factor {T V : E} (L : Generic (K:=K) T V) (f : T⟶V) (g : V⟶T) :
    f≫g = (f≫L.split.hom≫biproduct.π L.piece L.only≫ L.matchCell.hom) ≫
      (L.matchCell.inv≫biproduct.ι L.piece L.only≫L.split.inv≫g) := by
  have h : f≫g = ∑j,(f≫L.split.hom≫biproduct.π L.piece j) ≫ (biproduct.ι L.piece j≫L.split.inv≫g) := by
    simp only [Category.assoc]
    simp only [←Preadditive.comp_sum,←Preadditive.sum_comp,←Category.assoc (biproduct.π _ _)]
    rw [biproduct.total]
    simp
  rw [h,Finset.sum_eq_single L.only]
  · simp [Category.assoc]
  · intro k _ ne
    rcases L.disjoint k ne with zero|zero <;> simp [zero]
  · simp

include A in
/-- Base change of the integral matrix entries and the one generic
closed-cell summand force generic rank at most one. -/
theorem rank_le (f : O→+*K) (F : D⥤E)
    (scalar : ∀r : O,F.map (r • 𝟙 X) = (f r) • 𝟙 (F.obj X)) (L : Generic (K:=K) (F.obj X) (F.obj W)) :
    (M.map f).rank≤1 := by
  let U (j : Fin n) := F.map (inBasis M A j)
  let V (i : Fin m) := F.map (outBasis M A i)
  let i := L.matchCell.inv≫biproduct.ι _ L.only≫L.split.inv
  let p := L.split.hom≫biproduct.π _ L.only≫L.matchCell.hom
  choose a ha using fun k=>L.schur (i≫V k)
  choose b hb using fun l=>L.schur (U l≫p)
  let B : Matrix (Fin m) (Fin 1) K:=Matrix.of (fun k _=>a k)
  let C : Matrix (Fin 1) (Fin n) K:=Matrix.of (fun _ l=>b l)
  have product : M.map f=B*C := by
    ext k l
    have pair : (f (M k l)) • 𝟙 _=U l≫V k := by
      rw [←scalar,←basis_pair M A,F.map_comp]
    have r := factor L (U l) (V k)
    have eqn : U l ≫ V k=(U l≫p)≫(i≫V k) := by simpa [p,i,Category.assoc] using r
    rw [eqn,hb,ha,Linear.smul_comp,Linear.comp_smul,Category.id_comp,smul_smul] at pair
    have z : (f (M k l)-b l*a k) • 𝟙 (F.obj X)=0 := by rw [sub_smul,pair,sub_self]
    have scalarEqual := sub_eq_zero.mp ((smul_eq_zero.mp z).resolve_right L.nonzero)
    simpa [Matrix.mul_apply,B,C,mul_comm] using scalarEqual
  rw [product]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

end MuThree.Application.FlagLocalGeneric
