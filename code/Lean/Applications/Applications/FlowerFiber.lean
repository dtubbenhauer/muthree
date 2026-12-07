import MuThree.SmallPairings
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Tactic

noncomputable section
namespace MuThree.Application.Flower
open SmallWebs BinaryGeometry.Pairing MixedHom

private theorem actual_image (F : FoamInterpretation) (v : ℤ) :
    (∃ q j, (F.hom flower).scalar q j=v) ↔ (2:ℤ) ∣ v :=
  (ring_and_theta F).1.2.2.2 v

def image (F : FoamInterpretation) : AddSubgroup ℤ where
  carrier := {v | ∃ q j, (F.hom flower).scalar q j=v}
  zero_mem' := (actual_image F 0).mpr (dvd_zero _)
  add_mem' x y := (actual_image F _).mpr (dvd_add ((actual_image F _).mp x) ((actual_image F _).mp y))
  neg_mem' x := (actual_image F _).mpr (dvd_neg.mpr ((actual_image F _).mp x))

theorem image_eq (F : FoamInterpretation) : image F=AddSubgroup.zmultiples (2:ℤ) := by
  ext v
  exact (actual_image F v).trans Int.mem_zmultiples_iff.symm

/-- The cokernel of the actual integral composition image, as an
isomorphism of additive groups. -/
def cokernel (F : FoamInterpretation) : (ℤ ⧸ image F) ≃+ ZMod 2 :=
  (QuotientAddGroup.quotientAddEquivOfEq (image_eq F)).trans (Int.quotientZMultiplesNatEquivZMod 2)

/-- In the coordinates of the two actual primitive integral foams, all
degree-zero composites after extension of scalars are multiplication by
the single integral entry. -/
def composite {k : Type} [Field k] (F : FoamInterpretation) (a b : k) : k :=
  a*b*((F.hom flower).scalar (F.p flower) (F.i flower):ℤ)

def Retracts {k : Type} [Field k] (F : FoamInterpretation) :=
  ∃ p i : k, composite F p i=1

/-- Two summands would require independent sections and retractions with
both off-diagonal composites zero. -/
def TwoCopies {k : Type} [Field k] (F : FoamInterpretation) :=
  ∃ p q i j : k, composite F p i=1 ∧ composite F q j=1 ∧
    composite F p j=0 ∧ composite F q i=0

private theorem coordinate (F : FoamInterpretation) :
    (F.hom flower).scalar (F.p flower) (F.i flower)=2 ∨
    (F.hom flower).scalar (F.p flower) (F.i flower)= -2 := by
  have h := (ring_and_theta F).1.2.2.1
  omega

theorem residue_fields (F : FoamInterpretation) (k : Type) [Field k] :
    (Retracts (k:=k) F ↔ (2:k)≠0) ∧ ¬ TwoCopies (k:=k) F := by
  let m := (F.hom flower).scalar (F.p flower) (F.i flower)
  have equiv : (m:k)=0 ↔ (2:k)=0 := by
    rcases coordinate F with h|h <;> simp [m,h]
  constructor
  · constructor
    · rintro ⟨p,i,v⟩ z
      change p*i*(m:k)=1 at v
      simp [equiv.mpr z] at v
    · intro nz
      have ne : (m:k)≠0 := fun h => nz (equiv.mp h)
      exact ⟨(m:k)⁻¹,1,by change (m:k)⁻¹*1*m=1; simp [ne]⟩
  · rintro ⟨p,q,i,j,a,b,e,_⟩
    change p*i*(m:k)=1 at a
    change q*j*(m:k)=1 at b
    change p*j*(m:k)=0 at e
    rcases mul_eq_zero.mp e with z|z
    · rcases mul_eq_zero.mp z with z|z
      · simp [z] at a
      · simp [z] at b
    · simp [z] at a

/-- Degree b−s is the normalized closed-web coordinate for a mixed
map of degree −s. If |s| is positive then one of a putative retraction
and its section would be in a zero-dimensional graded piece. -/
theorem no_other_shifts (s : ℤ) (ns : s≠0) (w : Web)
    (t : Double.Diagram.Table) (raw : Double.Diagram.bracket 0 (mixed w)=some t)
    (h : monic w=true) (rank : Int → Nat)
    (cal : ∀ d, rank d=t.getD (0,(w.b:Int)-d) 0) :
    rank s=0 ∨ rank (-s)=0 := by
  simp [monic,raw] at h
  have vanishes (j : ℤ) (above : (w.b:ℤ)<j) : t.getD (0,j) 0=0 := by
    by_contra nz
    have member : (0,j)∈t := by
      by_contra no
      simp [Std.HashMap.getD_eq_fallback no] at nz
    have mem := (Std.HashMap.mem_iff_isSome_getElem?).mp member
    obtain ⟨v,eqn⟩ := Option.isSome_iff_exists.mp mem
    have upper := (h.2 0 j v eqn).2
    omega
  rcases lt_or_gt_of_ne ns with lo|hi
  · exact Or.inl ((cal s).trans (vanishes _ (by omega)))
  · exact Or.inr ((cal (-s)).trans (vanishes _ (by omega)))

/-- Read the entire rank table from the one actual mixed closure and
exclude every nonzero relative shift of a split copy. -/
theorem flower_shifted_rank :
    ∃ t : Double.Diagram.Table, Double.Diagram.bracket 0 (mixed flower)=some t ∧
      ∀ s : ℤ, s≠0 → t.getD (0,(flower.b:Int)-s) 0=0 ∨
        t.getD (0,(flower.b:Int)-(-s)) 0=0 := by
  have h := (features flower 2 flower_certificate).2.2.2.2.2
  cases raw : Double.Diagram.bracket 0 (mixed flower) with
  | none => simp [monic,raw] at h
  | some t =>
    exact ⟨t,rfl,fun s hs => no_other_shifts s hs flower t raw h
      (fun d => t.getD (0,(flower.b:Int)-d) 0) (fun _ => rfl)⟩

end MuThree.Application.Flower
