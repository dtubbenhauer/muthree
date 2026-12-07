import Applications.FlagClosedAdjunction
import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-! Passage from the shifted closed-cell complexes to ordinary middle
cohomology at a point. The bases and the entries of the matrix are
derived by applying the point functor to the same natural transformation.
The equivariant cohomology of the stabilizer need not be concentrated
in degree zero. -/
noncomputable section
namespace MuThree.Application.FlagPointSections
open CategoryTheory Limits FlagAdjunction FlagClosedAdjunction FlagGeomBranches
open scoped BigOperators

variable {O C : Type} [CommRing O] [Category.{0} C] [Preadditive C] [Linear O C] [HasFiniteBiproducts C]
  {S : ℤ→C} (F : C ⥤ ModuleCat.{0} O) [F.Additive] [F.Linear O]

/-- Only the middle shifted constant has nonzero ordinary stalk
cohomology in the middle degree. -/
structure Point (F : C⥤ModuleCat.{0} O) (S : ℤ→C) where
  constant : F.obj (S 0) ≃ₗ[O] O
  wrong (d : ℤ) (ne : d≠0) : Subsingleton (F.obj (S d))

variable (T : Point F S)
variable {A : C} {k l : ℕ} (deg : Fin l→ℤ) (hdeg : ∀j,deg j≠0)
  (E : A ≅ ⨁fun j : Fin k ⊕ Fin l=>S (degree deg j))

private def projection (j : Fin k ⊕ Fin l) := E.hom≫biproduct.π (fun j : Fin k ⊕ Fin l=>S (degree deg j)) j
private def inclusion (j : Fin k ⊕ Fin l) := biproduct.ι (fun j : Fin k ⊕ Fin l=>S (degree deg j)) j≫E.inv

private theorem total : ∑j,projection deg E j≫inclusion deg E j=𝟙 A := by
  let G:=fun j : Fin k ⊕ Fin l=>S (degree deg j)
  calc
    _ = E.hom≫(∑j,biproduct.π G j≫biproduct.ι G j)≫E.inv := by
      simp only [G,projection,inclusion,Preadditive.sum_comp,Preadditive.comp_sum,Category.assoc]
    _ = 𝟙 A := by rw [biproduct.total,Category.id_comp,Iso.hom_inv_id]

def coordinate : F.obj A ≃ₗ[O] (Fin k→O) where
  toFun x i:=T.constant ((F.map (projection deg E (.inl i))).hom x)
  invFun f:=∑j : Fin k,(F.map (inclusion deg E (.inl j))).hom (T.constant.symm (f j))
  map_add' a b:=by ext i;simp
  map_smul' c a:=by ext i;simp
  left_inv x:=by
    have identity := congrArg (fun f : End A=>(F.map f).hom x) (total deg E)
    simp only [F.map_sum,F.map_comp,F.map_id,ModuleCat.hom_sum,LinearMap.sum_apply,ModuleCat.hom_comp,
      LinearMap.comp_apply,ModuleCat.hom_id,LinearMap.id_apply] at identity
    rw [Fintype.sum_sum_type] at identity
    have zero (j : Fin l) : (F.map (projection deg E (.inr j))).hom x=0 :=
      (T.wrong _ (hdeg j)).elim _ _
    simpa only [zero,map_zero,Finset.sum_const_zero,add_zero,LinearEquiv.symm_apply_apply] using identity
  right_inv f:=by
    funext i
    simp only [map_sum]
    rw [Finset.sum_eq_single i]
    · have e : inclusion deg E (.inl i)≫projection deg E (.inl i)=𝟙 _ := by simp [inclusion,projection]
      change T.constant (((F.map (inclusion deg E (.inl i)))≫F.map (projection deg E (.inl i))).hom (T.constant.symm (f i)))=f i
      rw [←F.map_comp,e,F.map_id];simp
    · intro j _ ne
      have e : inclusion deg E (.inl j)≫projection deg E (.inl i)=0 := by
        simp only [inclusion,projection,Category.assoc,Iso.inv_hom_id_assoc,biproduct.ι_π_ne _ (fun h=>ne (Sum.inl.inj h))]
      change T.constant (((F.map (inclusion deg E (.inl j)))≫F.map (projection deg E (.inl i))).hom (T.constant.symm (f j)))=0
      rw [←F.map_comp,e,F.map_zero];simp
    · simp

variable {B : C} (P : Pieces S A B) (δ : A⟶B) (H : HZero O (S 0))

theorem matrix (f : Fin P.cols→O) :
    coordinate F T P.output P.outNotZero P.dst ((F.map δ).hom ((coordinate F T P.input P.inNotZero P.src).symm f)) =
       (middleMatrix P δ H).mulVec f := by
  funext i
  change T.constant ((F.map (projection P.output P.dst (.inl i))).hom ((F.map δ).hom
    (∑j : Fin P.cols,(F.map (inclusion P.input P.src (.inl j))).hom (T.constant.symm (f j)))))=_
  simp only [map_sum,Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  have e : inclusion P.input P.src (.inl j)≫δ≫projection P.output P.dst (.inl i)=
       middleMatrix P δ H i j • 𝟙 (S 0) := by
    change (biproduct.ι _ _≫P.src.inv)≫δ≫(P.dst.hom≫biproduct.π _ _)=_
    simp only [Category.assoc]
    apply H.evaluate.injective
    simp [middleMatrix,block,H.id]
  change T.constant ((F.map (inclusion P.input P.src (.inl j))≫F.map δ≫F.map (projection P.output P.dst (.inl i))).hom (T.constant.symm (f j)))=_
  rw [←F.map_comp,←F.map_comp,e,Functor.map_smul]
  simp [smul_eq_mul]
  have Hid:=congrArg (fun m : F.obj (S 0)⟶F.obj (S 0)=>m.hom (T.constant.symm (f j))) (F.map_id (S 0))
  exact (congrArg (fun z=>middleMatrix P δ H i j*T.constant z) Hid).trans (by simp)

end MuThree.Application.FlagPointSections
