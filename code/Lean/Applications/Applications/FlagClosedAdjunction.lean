import Applications.FlagGeomBranches
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! Derive the entire shifted-cell composition formula in 4F.1 from
the two actual adjunctions, the full and faithful closed inclusion,
and biproduct decompositions of its two restrictions. -/
noncomputable section
namespace MuThree.Application.FlagClosedAdjunction
open CategoryTheory Limits FlagAdjunction FlagGeomBranches
open scoped BigOperators

variable {O C D : Type} [CommRing O] [Category.{0} C] [Category.{0} D] [Preadditive C] [Preadditive D]
  [Linear O C] [Linear O D] [HasFiniteBiproducts C]

/-- For a closed inclusion, pushing the natural map i!E→i*E forward
gives the composite through E of the counit and the unit. -/
def localMap (push : C⥤D) [push.Full] (bang star : D⥤C) (R : push ⊣ bang) (L : star ⊣ push) (E : D) :
    bang.obj E ⟶ star.obj E := push.preimage (R.counit.app E≫L.unit.app E)

def closedEnd (push : C⥤D) [push.Full] [push.Faithful] [push.Additive] [push.Linear O] (X : C) :
    End (push.obj X) ≃ₗ[O] End X :=
  (LinearEquiv.ofBijective (push.mapLinearMap O) ⟨push.map_injective,push.map_surjective⟩).symm

theorem closed_eval (push : C⥤D) [push.Full] [push.Faithful] [push.Additive] [push.Linear O] (X : C)
    (a : End (push.obj X)) : push.map (closedEnd (O:=O) push X a)=a :=
  (closedEnd (O:=O) push X).symm_apply_apply a

theorem compose (push : C⥤D) [push.Full] [push.Faithful] [push.Additive] [push.Linear O]
    (bang star : D⥤C) (R : push ⊣ bang) (L : star ⊣ push) (X : C) (E : D)
    (a : push.obj X⟶E) (b : E⟶push.obj X) :
    closedEnd (O:=O) push X (a≫b) = R.homEquiv X E a ≫ localMap push bang star R L E ≫ (L.homEquiv E X).symm b := by
  apply push.map_injective
  rw [closed_eval,push.map_comp,push.map_comp,localMap,push.map_preimage]
  have l := (R.homEquiv X E).symm_apply_apply a
  have r := (L.homEquiv E X).apply_symm_apply b
  change push.map (R.homEquiv X E a) ≫ R.counit.app E = a at l
  change L.unit.app E ≫ push.map ((L.homEquiv E X).symm b) = b at r
  simp only [Category.assoc,r]
  rw [←Category.assoc,l]

private def into {ι : Type} [Fintype ι] (S : ι→C) (X E : C) (f : E ≅ ⨁S) :
    (X⟶E) ≃ ((j : ι)→X⟶S j) where
  toFun a j:=a≫f.hom≫biproduct.π S j
  invFun b:=biproduct.lift b≫f.inv
  left_inv a:=by
    apply (cancel_mono f.hom).mp
    apply biproduct.hom_ext
    intro j
    simp
  right_inv b:=by funext j;simp

private def outof {ι : Type} [Fintype ι] (S : ι→C) (E X : C) (f : E ≅ ⨁S) :
    (E⟶X) ≃ ((j : ι)→S j⟶X) where
  toFun a j:=biproduct.ι S j≫f.inv≫a
  invFun b:=f.hom≫biproduct.desc b
  left_inv a:=by
    apply (cancel_epi f.inv).mp
    apply biproduct.hom_ext'
    intro j
    simp
  right_inv b:=by funext j;simp

/-- An independently chosen identification of the hypercohomology of each
restriction on the closed cell with finite direct sums of shifted constant
objects. There is no matrix, precomputed ideal or mixed composition law in
this input. -/
structure Pieces (S : ℤ→C) (A B : C) where
  rows : ℕ
  cols : ℕ
  otherIn : ℕ
  otherOut : ℕ
  input : Fin otherIn→ℤ
  output : Fin otherOut→ℤ
  inNotZero (j) : input j≠0
  outNotZero (i) : output i≠0
  src : A ≅ ⨁fun j : Fin cols ⊕ Fin otherIn=>S (degree input j)
  dst : B ≅ ⨁fun i : Fin rows ⊕ Fin otherOut=>S (degree output i)

variable {S : ℤ→C} {A B : C} (P : Pieces S A B) (δ : A⟶B)

def block (i : Fin P.rows ⊕ Fin P.otherOut) (j : Fin P.cols ⊕ Fin P.otherIn) :
    S (degree P.input j)⟶S (degree P.output i) :=
  biproduct.ι (fun j : Fin P.cols ⊕ Fin P.otherIn=>S (degree P.input j)) j≫P.src.inv≫δ≫P.dst.hom≫
    biproduct.π (fun i : Fin P.rows ⊕ Fin P.otherOut=>S (degree P.output i)) i

def middleMatrix (H : HZero O (S 0)) : Matrix (Fin P.rows) (Fin P.cols) O :=
  Matrix.of fun i j=>H.evaluate (block P δ (.inl i) (.inl j))

private theorem middleBlock (H : HZero O (S 0)) (i j) :
    block P δ (.inl i) (.inl j) = middleMatrix P δ H i j • 𝟙 (S 0) := by
  apply H.evaluate.injective
  simp [middleMatrix,H.id]

private theorem expanded {U : C} (u : U⟶A) (v : B⟶U) :
    u≫δ≫v=∑i,∑j,(into _ _ _ P.src u j)≫block P δ i j≫(outof _ _ _ P.dst v i) := by
  simp only [into,outof,Equiv.coe_fn_mk,block,Category.assoc]
  simp only [←Preadditive.comp_sum,←Preadditive.sum_comp,←Category.assoc (biproduct.π _ _)]
  simp [biproduct.total]

/-- The closed-cell adjunction input previously expressed in individual
coordinates now follows for the natural transformation and its literal
middle-degree matrix. -/
def cell (push : C⥤D) [push.Full] [push.Faithful] [push.Additive] [push.Linear O]
    (bang star : D⥤C) (R : push ⊣ bang) (L : star ⊣ push) (E : D)
    (P : Pieces S (bang.obj E) (star.obj E)) (H : HZero O (S 0))
    (negative : ∀a b : ℤ,b<a → ∀z : S a⟶S b,z=0) :
    Cell S (push.obj (S 0)) E (middleMatrix P (localMap push bang star R L E) H) where
  moreIn:=P.otherIn;moreOut:=P.otherOut;inGrade:=P.input;outGrade:=P.output
  inDifferent:=P.inNotZero;outDifferent:=P.outNotZero;negative:=negative
  scalar:=H.evaluate;scalar_id:=H.id
  closedEnd:=closedEnd push _
  closed_id:=push.map_injective ((closed_eval push _ _).trans (push.map_id _).symm)
  adjIn:=(R.homEquiv _ _).trans (into _ _ _ P.src)
  adjOut:=(L.homEquiv _ _).symm.trans (outof _ _ _ P.dst)
  component:=block P (localMap push bang star R L E)
  middle:=middleBlock P _ H
  compose u v:=(compose push bang star R L (S 0) E u v).trans (expanded P _ _ _)

end MuThree.Application.FlagClosedAdjunction
