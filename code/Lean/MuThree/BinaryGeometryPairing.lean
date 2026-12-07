import MuThree.BinaryGeometryFoamMovie
import MuThree.RedCount

/-! Rank-one integral pairings independent of a chosen web. The two groups
are genuine universal-construction quotients. Their composition is read in
the coordinate of the identity cylinder of the matching. A sign choice in
one basis changes the recorded scalar by a unit only. -/
namespace MuThree.BinaryGeometry.Pairing
open MuThree.MixedHom

structure IntegralPair where
  inclusion : Presentation
  projection : Presentation
  scalar : State projection → State inclusion → Int
  left (d : Int) (p : State projection) (i : State inclusion) : scalar (scale projection d p) i=d*scalar p i
  right (d : Int) (p : State projection) (i : State inclusion) : scalar p (scale inclusion d i)=d*scalar p i

def basisVector (P : Presentation) (b : Basis P 1) := b.vector (fun _ => 1)

def index (P : Presentation) (b : Basis P 1) (x : State P) := b.coord x 0

theorem factor_basis (P : Presentation) (b : Basis P 1) (x : State P) :
    x=scale P (index P b x) (basisVector P b) := by
  have coords : b.coord x=b.coord (scale P (index P b x) (basisVector P b)) := by
    funext j
    have eq : j=0 := Fin.ext (by omega)
    rw [eq,b.scalar,basisVector,b.coordinates,Int.mul_one]
    rfl
  exact (b.recover x).symm.trans ((congrArg b.vector coords).trans (b.recover _))

/-- Integral generation in a universal-construction quotient. -/
def Generates (P : Presentation) (f : State P) := ∀ x, ∃ z, x=scale P z f

theorem primitive_generates (P : Presentation) (b : Basis P 1) (x : State P) (h : (index P b x).natAbs=1) :
    Generates P x := by
  intro y
  obtain ⟨z,hz⟩ := MuThree.FoamTrace.generates_rank_one _ h (index P b y)
  refine ⟨z,?_⟩
  have coords : b.coord y=b.coord (scale P z x) := by
    funext j
    have e : j=0 := Fin.ext (by omega)
    rw [e,b.scalar]; exact hz.symm
  exact (b.recover y).symm.trans ((congrArg b.vector coords).trans (b.recover _))

def FullAt (F : IntegralPair) (i : State F.inclusion) (p : State F.projection) (n : Nat) :=
  Generates F.inclusion i ∧ Generates F.projection p ∧ (F.scalar p i).natAbs=n ∧
    ∀ v : Int, (∃ q j, F.scalar q j=v) ↔ (n:Int) ∣ v

theorem full_of_indices (F : IntegralPair) (bi : Basis F.inclusion 1) (bp : Basis F.projection 1)
    (i : State F.inclusion) (p : State F.projection) (n : Nat)
    (pi : (index _ bi i).natAbs=1) (pp : (index _ bp p).natAbs=1) (value : (F.scalar p i).natAbs=n) :
    FullAt F i p n := by
  have igen := primitive_generates _ bi i pi
  have pgen := primitive_generates _ bp p pp
  refine ⟨igen,pgen,value,?_⟩
  have sign : F.scalar p i=(n:Int) ∨ F.scalar p i= -(n:Int) := by
    apply Int.natAbs_eq_natAbs_iff.mp
    simpa using value
  intro v
  constructor
  · rintro ⟨q,j,rfl⟩
    obtain ⟨a,rfl⟩ := pgen q
    obtain ⟨b,rfl⟩ := igen j
    rw [F.left,F.right]
    rcases sign with h|h <;> rw [h]
    · exact ⟨a*b,by ac_rfl⟩
    · exact ⟨-(a*b),by simp [Int.mul_neg]; ac_rfl⟩
  · rintro ⟨c,rfl⟩
    rcases sign with h|h
    · exact ⟨scale _ c p,i,by rw [F.left,h,Int.mul_comm]⟩
    · exact ⟨scale _ (-c) p,i,by rw [F.left,h,Int.neg_mul_neg,Int.mul_comm]⟩

end MuThree.BinaryGeometry.Pairing
