import Applications.EmptyFoam
import Applications.SignedWebEquivalence
import Mathlib.CategoryTheory.Preadditive.SingleObj
import Mathlib.Algebra.Field.Equiv

/-! Rouquier §4.3.4 and §4.4.3 applied to the field 2-actions of LQR
Proposition 3.8. The relative input is the general word restriction of the
canonical evaluation (M,N) ↦ M(N) on a genuine k-linear 2-representation.
It is applied here only after proving integrability of the supported slots,
the highest-weight test, the scalar end ring of the vacuum, and the zero
specialization of every deformation coordinate. -/
noncomputable section
namespace MuThree.Application.RouquierEvaluation
open CategoryTheory EmptyFoam CyclotomicFoams FoamWordComparison
open scoped TensorProduct

def conjugate {C : Type} [Category.{0} C] [Preadditive C] {X Y : C} (e : X ≅ Y) :
    End Y ≃+* End X where
  toFun f:=e.hom ≫ f ≫ e.inv
  invFun f:=e.inv ≫ f ≫ e.hom
  left_inv f:=by simp
  right_inv f:=by simp
  map_mul' a b:=by simp [End.mul_def]
  map_add' a b:=by
    change e.hom ≫ ((a+b) : Y⟶Y) ≫ e.inv=(e.hom ≫ a ≫ e.inv)+(e.hom ≫ b ≫ e.inv)
    rw [Preadditive.add_comp,Preadditive.comp_add]

/-- Subtracting the prescribed simple roots changes the two slots on
either side of each root. The signed weight is indexed by all slots. -/
def after {m : ℕ} (v : Slots m) (b : Fin m→ℕ) : Slots m :=
  fun t => v t+(∑ j : Fin m,if j.succ=t then (b j:ℤ) else 0)-
                 ∑ j : Fin m,if j.castSucc=t then (b j:ℤ) else 0

abbrev WordRing (K : Type) [Field K] (m n : ℕ) (edge : ℕ→Bool) (b wt : Fin m→ℕ) :=
  K ⊗[ℤ] Source m n edge b wt

private local instance wordPreadditive (K : Type) [Field K] (m n : ℕ) (edge : ℕ→Bool) (b wt : Fin m→ℕ) :
    Preadditive (SingleObj (WordRing K m n edge b wt)) :=
  @CategoryTheory.instPreadditiveSingleObj (WordRing K m n edge b wt) (inferInstanceAs (Ring (K ⊗[ℤ] Source m n edge b wt)))

/-- A uniform coordinate dictionary for genuine strong type-A
2-representations over a field (Brundan's identification of presentations).
The objects, root functors, homogeneous central parameters, and actions on
word generators name the data of the general theory. The interface has
no field about full faithfulness, the rectangular web or a particular
coefficient matrix. -/
structure Actions (K : Type) [Field K] (m : ℕ) where
  Rep : Type 1
  cat : Rep → Slots m → Type
  [category : ∀V v,Category.{0} (cat V v)]
  [add : ∀V v,Preadditive (cat V v)]
  [linear : ∀V v,Linear K (cat V v)]
  raise (V v) (j : Fin m) : cat V v ⥤ cat V (translate v j 1)
  word (V v) (X : cat V v) (n : ℕ) (b : Fin m→ℕ) : cat V (after v b)
  generator (V v) (X : cat V v) {n : ℕ} (edge : ℕ→Bool) (b : Fin m→ℕ) :
    Gen m n→End (word V v X n b)
  parameter (V v) (X : cat V v) (highest : Fin m→ℕ) (i : Fin m) (j : Fin (highest i)) : End X

attribute [instance] Actions.category Actions.add Actions.linear

variable {K : Type} [Field K] {m : ℕ} (L : Actions K m)

def Alive (V : L.Rep) (v : Slots m) : Prop := ∃X : L.cat V v, 𝟙 X ≠ 0

def Integrable (V : L.Rep) : Prop := ∀v,Alive L V v → ∀i : Fin m,
  ∃ n : ℕ,¬Alive L V (translate v i n) ∧ ¬Alive L V (translate v i (-(n:ℤ)))

/-- The general fully faithful functor restricted to the full subcategory
on the sum of lowering words. Its source is the literal one-object category
on the scalar extension of the cyclotomic KLR word algebra. Its codomain
is the weight category of the very same 2-representation and the image
object is canonically the lowering-word sum applied to the chosen vacuum.
The generator equality is action compatibility of the evaluation functor.
The source algebra here is the *reduced* algebra of Rouquier §4.4.1. -/
structure Evaluation (V : L.Rep) (v : Slots m) (X : L.cat V v)
    (n : ℕ) (edge : ℕ→Bool) (b wt : Fin m→ℕ) where
  functor : SingleObj (WordRing K m n edge b wt) ⥤ L.cat V (after v b)
  [additive : functor.Additive]
  [full : functor.Full]
  [faithful : functor.Faithful]
  atWord : functor.obj (SingleObj.star _) ≅ L.word V v X n b
  action (t : Gen m n) : conjugate atWord (L.generator V v X edge b t) =
    functor.map (X:=SingleObj.star _) (Y:=SingleObj.star _) (1 ⊗ₜ[ℤ] (diagram t : Source m n edge b wt))

attribute [instance] Evaluation.additive Evaluation.full Evaluation.faithful

/-- Rouquier §4.3.4, p. 30, gives full faithfulness. Theorems 4.24–25,
pp. 33–34, identify its universal source. Augmenting the polynomial
coefficient ring of §4.4.1 gives the undeformed algebra on this word.
All roots, weights, actions, highest vectors and target categories vary. -/
def Universal := ∀ (V : L.Rep) (v : Slots m) (X : L.cat V v) (highest : Fin m→ℕ),
  (∀i : Fin m,v i.castSucc-v i.succ=(highest i:ℤ)) →
  Integrable L V → (∀i : Fin m,𝟙 ((L.raise V v i).obj X)=0) →
  (𝟙 X≠0) → (∀f : End X,∃k : K,f=algebraMap K (End X) k) →
  (∀i j,L.parameter V v X highest i j=0) →
  ∀ n edge b,Nonempty (Evaluation L V v X n edge b highest)

/-- The LQR action over an arbitrary field (Lemma 3.7, Proposition 3.8)
and the ordinary evaluation of closed foams. The slot support, the grading
of z_(i,j) (Rouquier, proof of 4.25), and scalar extension of the signed
dots and crossings are sufficient; the field isomorphism on words is not
an input. -/
structure Signed {R : Type} [Ring R] (r n : ℕ) (b : Fin m→ℕ) (g : Gen m n→R) where
  rep : L.Rep
  top : L.cat rep (rectangular m r)
  slots (v) (supported : Alive L rep v) : Supported v
  closed : Empty K (End top)
  degree (i j) : L.parameter rep (rectangular m r) top (coefficient r) i j∈closed.part (2*((j.val:ℤ)+1))
  lowerEnd : (K ⊗[ℤ] R) ≃+* End (L.word rep (rectangular m r) top n b)
  elementary (t : Gen m n) :
    lowerEnd (1 ⊗ₜ[ℤ] g t)=L.generator rep (rectangular m r) top (toSink r) b t

variable {R : Type} [Ring R] {r n : ℕ} {b : Fin m→ℕ} {g : Gen m n→R}

/-- Apply both published results at the actual rectangle. -/
def evaluate (U : Universal L) (S : Signed L r n b g) :
    Evaluation L S.rep (rectangular m r) S.top n (toSink r) b (coefficient r) := by
  apply Classical.choice
  apply U
  · exact dominant r
  · intro v h i
    obtain ⟨hi,lo⟩:=EmptyFoam.integrable v (S.slots v h) i
    exact ⟨4,fun t=>hi (S.slots _ t),fun t=>lo (S.slots _ t)⟩
  · intro i
    by_contra nz
    exact killed r i (S.slots _ ⟨_,nz⟩)
  · intro h
    have z:=congrArg (scalars S.closed) h
    change scalars S.closed 1=scalars S.closed 0 at z
    rw [map_one,map_zero] at z
    exact one_ne_zero z
  · exact scalar_only S.closed
  · exact central_parameters S.closed _ _ S.degree

def extend (K A : Type) [Field K] [Ring A] : A→+*K ⊗[ℤ] A :=
  (Algebra.TensorProduct.includeRight : A →ₐ[ℤ] K ⊗[ℤ] A).toRingHom

def sourceEnd (A : Type) [Ring A] : A ≃+* End (SingleObj.star A) where
  toFun a:=a
  invFun a:=a
  left_inv _:=rfl
  right_inv _:=rfl
  map_mul' _ _:=rfl
  map_add' _ _:=rfl

def fibre (U : Universal L) (S : Signed L r n b g) :
    Fibre (edge:=toSink r) (β:=b) (highest:=coefficient r) g where
  sourceCat:=SingleObj (WordRing K m n (toSink r) b (coefficient r))
  targetCat:=L.cat S.rep (after (rectangular m r) b)
  comparison:=(evaluate L U S).functor
  word:=SingleObj.star (WordRing K m n (toSink r) b (coefficient r))
  fromKLR:=by exact (sourceEnd (WordRing K m n (toSink r) b (coefficient r))).toRingHom.comp (extend K _)
  fromFoams:=by exact (conjugate (evaluate L U S).atWord).toRingHom.comp (S.lowerEnd.toRingHom.comp (extend K R))
  generators t:=by
    change conjugate (evaluate L U S).atWord (S.lowerEnd (1 ⊗ₜ[ℤ] g t)) = (evaluate L U S).functor.map (X:=SingleObj.star _) (Y:=SingleObj.star _) (1 ⊗ₜ[ℤ] (diagram t : Source m n (toSink r) b (coefficient r)))
    exact (congrArg (conjugate (evaluate L U S).atWord) (S.elementary t)).trans ((evaluate L U S).action t)

/-- Scalar change on *both* actual word lattices, for the literal quotient
field ℤ/(p). Every positive-characteristic field action is available from
the same LQR theorem; only the prime fields are needed for integral descent. -/
def residueField (p : ℕ) (hp : p.Prime) : Field (ResidueScalar p) := by
  letI : Fact p.Prime := ⟨hp⟩
  exact (MulEquiv.isField (ZMod p) (Field.toIsField _) (Int.quotientSpanNatEquivZMod p).toMulEquiv).toField

structure Fields (m n r : ℕ) (b : Fin m→ℕ) {R : Type} [Ring R] (g : Gen m n→R) where
  actions (K : Type) [Field K] : Actions K m
  rouquier (K : Type) [Field K] : Universal (actions K)
  signed (K : Type) [Field K] : Signed (actions K) r n b g

def residue (a : Fields m n r b g) (p : ℕ) (hp : p.Prime) :
    ScalarFibre (edge:=toSink r) (β:=b) (highest:=coefficient r) g p := by
  letI : Field (ResidueScalar p):=residueField p hp
  let k := ResidueScalar p
  let V:=a.signed k
  let F:=evaluate (a.actions k) (a.rouquier k) V
  exact {eval:=fibre (a.actions k) (a.rouquier k) V
         sourceBC:=(sourceEnd (WordRing k m n (toSink r) b (coefficient r))).toAddEquiv
         targetBC:=(V.lowerEnd.trans (conjugate F.atWord)).toAddEquiv
         sourceOn:=fun _=>rfl
         targetOn:=fun _=>rfl}

/-- Data required by the integral word isomorphism and signed projective
equivalence, now obtained from the general LQR and Rouquier theorems.
The input consists only of elementary integral foams, their equioriented
relations and their underlying field actions. -/
def diagramData {T : Type} [Ring T] (q : R →+* T) (faithful : Function.Injective q)
    (g₀ : Gen m n→R) (rel : KLR (fun _=>false) b (q ∘ g₀))
    (facet : Facets (rectangle r) g₀)
    (a : Fields m n r b (reorient (fun _=>false) (toSink r) g₀)) :
    SignedWebEquivalence.DiagramData (n:=n) r b R T where
  extend:=q
  faithful:=faithful
  generators:=g₀
  relations:=rel
  facets:=facet
  generic:=fibre (a.actions ℚ) (a.rouquier ℚ) (a.signed ℚ)
  scalar:=(sourceEnd (WordRing ℚ m n (toSink r) b (coefficient r))).toAddEquiv
  genericOn _:=rfl
  residues:=residue a

end MuThree.Application.RouquierEvaluation
