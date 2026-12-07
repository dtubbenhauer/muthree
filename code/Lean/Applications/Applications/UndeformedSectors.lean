import Applications.FlowerDeformation
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Ring.Idempotent
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! §5A. Recover the ordinary c=0 sector from evaluation at c=1. The
global endomorphism algebra may be noncommutative; c is central. -/
noncomputable section
namespace MuThree.Application.DeformedFlower
open Packing Polynomial SmallWebs
open scoped Polynomial

variable {K A B I : Type} [Field K] [Ring A]

/-- For an algebra with a finite K[c]-basis, a nonzero idempotent has a
nonzero image in the actual c=0 fiber, in the coordinates of that basis. -/
theorem nonzero_constant [Algebra K[X] A] [Fintype B] (b : _root_.Basis B K[X] A)
    (e : A) (idemp : IsIdempotentElem e) (nonzero : e≠0) :
    ∃i, (b.repr e i).coeff 0 ≠ 0 := by
  classical
  by_contra! none
  let z : A := ∑ i, (b.repr e i).divX • b i
  have once : e=(X : K[X]) • z := by
    apply b.repr.injective
    ext i j
    have ez : b.repr z i=(b.repr e i).divX := congrFun (b.repr_sum_self (fun k => (b.repr e k).divX)) i
    simp only [map_smul,Finsupp.smul_apply,smul_eq_mul,ez]
    exact congrArg (fun t : K[X] => t.coeff j) (by simpa [none i] using (X_mul_divX_add (b.repr e i)).symm)
  have powers (k : ℕ) : ∃z : A, e=(X^k : K[X]) • z := by
    induction k with
    | zero => exact ⟨e,by simp⟩
    | succ k ih =>
      obtain ⟨y,hy⟩ := ih
      refine ⟨y*z,?_⟩
      calc e=e*e := idemp.symm
           _=((X^k : K[X]) • y)*((X : K[X]) • z) := congrArg₂ (·*·) hy once
           _=_ := by rw [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul,pow_succ]
  apply nonzero
  apply b.repr.injective
  ext i j
  obtain ⟨y,ey⟩ := powers (j+1)
  simp [ey,Polynomial.coeff_X_pow_mul']

variable [DecidableEq I] [Algebra K A]

/-- The split theory acts on all states of a fixed boundary. The selected
periodic exterior is a subset of those states. Compression of a general
endomorphism is merely linear. -/
structure Block (J K A : Type) [Fintype J] [DecidableEq J] [Field K] [Ring A] [Algebra K A] where
  All : Type
  [finite : Fintype All]
  [decide : DecidableEq All]
  embed : J ↪ All
  eval : A →ₐ[K] Matrix All All K
attribute [instance] Block.finite Block.decide

variable {J : Type} [Fintype J] [DecidableEq J]
def compress (T : Block J K A) : A →ₗ[K] Matrix J J K where
  toFun z := (T.eval z).submatrix T.embed T.embed
  map_add' x y := by ext; simp [Matrix.submatrix_apply]
  map_smul' c x := by ext; simp [Matrix.submatrix_apply]

theorem compress_one (T : Block J K A) : compress T 1=1 := by
  classical
  ext i j
  simp [compress,Matrix.one_apply]

theorem compress_mul (T : Block J K A) (e z : A)
    (outside : ∀ i k, k∉Set.range T.embed → T.eval e (T.embed i) k=0) :
    compress T (e*z)=compress T e*compress T z := by
  classical
  ext i j
  simp only [compress,LinearMap.coe_mk,AddHom.coe_mk,map_mul,Matrix.submatrix_apply,Matrix.mul_apply]
  let keep := (Finset.univ : Finset J).map T.embed
  let f (k : T.All) := T.eval e (T.embed i) k*T.eval z k (T.embed j)
  change ∑ k,f k=∑ k:J,f (T.embed k)
  calc _=∑ k∈keep,f k := by
         symm
         apply Finset.sum_subset (Finset.subset_univ _)
         intro x _ hx
         have ext : x∉Set.range T.embed := by
           rintro ⟨k,rfl⟩
           apply hx
           exact Finset.mem_map.mpr ⟨k,Finset.mem_univ _,rfl⟩
         simp [f,outside i x ext]
       _=_ := by simp [keep]

/-- Inserting an endomorphism of the six local arcs amounts to composing
with the unnormalized cap and cup. Stacking two such diagrams leaves the
one-disk round trip between them. On disjoint disks, isotopy interchanges
the two insertions. The c=1 matrix map is the fixed-color block. -/
structure Gluing (F : FoamInterpretation) (H : Composition K F) (G : Exterior (I:=I) F H)
    (U : Finset I) (A : Type) [Ring A] [Algebra K A] where
  sandwich (a : I) : ArcEnds K →ₗ[K] A
  stack (a : I) (ha : a∈U) : sandwich a unitArc * sandwich a unitArc =
    sandwich a (H.stack (F.p flower) (F.i flower))
  apart (a b : I) (ha : a∈U) (hb : b∈U) (ne : a≠b) :
    Commute (sandwich a unitArc) (sandwich b unitArc)
  full : Block (States U) K A
  vertical (a : I) (ha : a∈U) (i : States U) (k : full.All) (outside : k∉Set.range full.embed) :
    full.eval (sandwich a unitArc) (full.embed i) k=0
  entry (a : I) (ha : a∈U) : compress full (sandwich a unitArc)=G.cup U a*G.cap U a

variable {F : FoamInterpretation} {H : Composition K F} {G : Exterior (I:=I) F H} {U : Finset I}
variable (S : Gluing F H G U A)
def projector (a : I) : A := (scalar F : K)⁻¹ • S.sandwich a unitArc
def factor (p : I×Bool) : A := if p.2 then projector S p.1 else 1-projector S p.1
def packed (xs : List (I×Bool)) : A := (xs.map (factor S)).prod

theorem projector_idem (a : I) (ha : a∈U) (two : (2:K)≠0) : IsIdempotentElem (projector S a) := by
  change (_ • _) * (_ • _)=_
  rw [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,S.stack a ha,universal_composite F H,map_smul,
    smul_smul _ (scalar F : K),inv_mul_cancel₀ (scalar_ne F two),one_smul]
  rfl

theorem projector_comm (a b : I) (ha : a∈U) (hb : b∈U) :
    Commute (projector S a) (projector S b) := by
  by_cases ne : a=b
  · subst b; exact .refl _
  change (_ • _) * (_ • _)=(_ • _) * (_ • _)
  simp only [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,(S.apart a b ha hb ne).eq]

theorem packed_idem (xs : List (I×Bool)) (h : ∀p∈xs,p.1∈U) (two : (2:K)≠0) :
    IsIdempotentElem (packed S xs) := by
  have each (p : I×Bool) (hp : p.1∈U) : IsIdempotentElem (factor S p) := by
    cases k : p.2 <;> simp only [factor,k,if_false,if_true,Bool.false_eq_true]
    · exact (projector_idem S _ hp two).one_sub
    · exact projector_idem S _ hp two
  have commute (p q : I×Bool) (hp : p.1∈U) (hq : q.1∈U) : Commute (factor S p) (factor S q) := by
    have eqn := projector_comm S _ _ hp hq
    cases a : p.2 <;> cases b : q.2 <;> simp only [factor,a,b,if_false,if_true,Bool.false_eq_true]
    · exact (Commute.one_left _).sub_left ((Commute.one_right _).sub_right eqn)
    · exact (Commute.one_left _).sub_left eqn
    · exact (Commute.one_right _).sub_right eqn
    · exact eqn
  induction xs with
  | nil => exact IsIdempotentElem.one
  | cons p ps ih =>
    have hp := h p (by simp)
    have ht (q : I×Bool) (hq : q∈ps) := h q (by simp [hq])
    have move : Commute (factor S p) (packed S ps) := by
      apply Commute.list_prod_right
      intro x eq
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp eq
      exact commute p q hp (ht q hq)
    exact (each p hp).mul_of_commute move (ih ht)

theorem image_packed (xs : List (I×Bool)) (h : ∀p∈xs,p.1∈U) (two : (2:K)≠0) :
    compress S.full (packed S xs)=sector (normalized F H G two) U xs := by
  induction xs with
  | nil => simp [packed,sector,compress_one]
  | cons p ps ih =>
    have hi := h p (by simp)
    have tail := ih (fun q hq => h q (by simp [hq]))
    have act (z : A) : compress S.full ((projector S p.1)*z)=proj (normalized F H G two) U p.1*compress S.full z := by
      rw [projector,Algebra.smul_mul_assoc,map_smul,compress_mul _ _ _ (S.vertical _ hi),S.entry _ hi]
      simp [proj,normalized,Matrix.mul_smul]
    change compress S.full ((factor S p)*(packed S ps))=side _ _ p*sector _ _ ps
    cases hp : p.2 <;> simp [factor,side,hp,sub_mul,act,tail]

/-- Main nonvanishing assertion at the ordinary dot relation c=0.
The free graded algebra is supplied by the published foam decompositions. -/
theorem ordinary_sector [CharZero K] [Algebra K[X] A] [Fintype B] (b : _root_.Basis B K[X] A)
    (xs : List (I×Bool)) (disjoint : (xs.map Prod.fst).Nodup) (h : ∀p∈xs,p.1∈U) :
    ∃i, (b.repr (packed S xs) i).coeff 0≠0 := by
  have two : (2:K)≠0 := by norm_num
  apply nonzero_constant b _ (packed_idem S xs h two)
  intro eqn
  have rhs := fixed_sector F H G U xs disjoint h
  rw [←image_packed S xs h two,eqn,map_zero] at rhs
  exact rhs rfl

end MuThree.Application.DeformedFlower
