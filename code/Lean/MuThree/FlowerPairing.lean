import MuThree.MixedHom
import MuThree.Order

/-! Lemma 2A.1, pp. 8 and 10–11. In degree zero each mixed group has an
integral basis. Reflection identifies the indices of the two distinguished
foams. The integral composition and its cokernel are calculated here. -/
namespace MuThree.Flower

def pairing (matrix : Int) (a b : Int) := matrix*a*b

theorem primitive_pair (matrix a b : Int) (reflect : a.natAbs=b.natAbs)
    (evaluated : (pairing matrix a b).natAbs=2) :
    a.natAbs=1 ∧ b.natAbs=1 ∧ matrix.natAbs=2 := by
  unfold pairing at evaluated
  rw [Int.natAbs_mul,Int.natAbs_mul,←reflect] at evaluated
  have pos : 0<matrix.natAbs := by
    apply Classical.byContradiction
    intro h
    have : matrix.natAbs=0 := by omega
    simp [this] at evaluated
  have nz : 0<a.natAbs := by
    apply Classical.byContradiction
    intro h
    have : a.natAbs=0 := by omega
    simp [this] at evaluated
  have one : a.natAbs=1 := by
    apply Classical.byContradiction
    intro h
    have two : 2≤a.natAbs := by omega
    have prod := Nat.mul_le_mul (Nat.mul_le_mul (show 1≤matrix.natAbs by omega) two) two
    omega
  simp [one] at evaluated
  exact ⟨one,reflect ▸ one,evaluated⟩

theorem full_image (matrix u : Int) :
    (∃ a b, pairing matrix a b=u) ↔ matrix ∣ u := by
  constructor
  · rintro ⟨a,b,rfl⟩
    exact ⟨a*b,Int.mul_assoc ..⟩
  · rintro ⟨c,rfl⟩
    exact ⟨c,1,by simp [pairing]⟩

theorem image_two (matrix a b u : Int) (reflect : a.natAbs=b.natAbs)
    (evaluated : (pairing matrix a b).natAbs=2) :
    (∃ x y, pairing matrix x y=u) ↔ (2:Int) ∣ u := by
  have hm := (primitive_pair _ _ _ reflect evaluated).2.2
  have alt : matrix=2 ∨ matrix= -2 := by omega
  rw [full_image]
  rcases alt with rfl|rfl <;> simp

/-- Cokernel of the integral one-by-one form, presented as cosets of its
image. Taking the remainder modulo two gives an additive bijection to Fin 2. -/
def evenDiff : Setoid Int where
  r x y := (2:Int)∣x-y
  iseqv := ⟨by intro; omega,by intros; omega,by intros; omega⟩

abbrev Cokernel := Quotient evenDiff

def residue : Cokernel → Fin 2 :=
  Quotient.lift (fun z => ⟨(z%2).toNat,by omega⟩) (by
    intro a b h
    change (2:Int) ∣ a-b at h
    apply Fin.ext
    dsimp
    omega)

def representative (i : Fin 2) : Cokernel := Quotient.mk evenDiff (i.val:Int)

theorem residue_representative (i : Fin 2) : residue (representative i)=i := by
  apply Fin.ext
  change (((i.val:Int)%2).toNat)=i.val
  have := i.isLt
  omega

theorem representative_residue (x : Cokernel) : representative (residue x)=x := by
  induction x using Quotient.inductionOn with
  | _ z =>
    apply Quotient.sound
    change (2:Int) ∣ ((z%2).toNat:Int)-z
    omega

theorem residue_add (a b : Int) : residue (Quotient.mk evenDiff (a+b)) =
    residue (Quotient.mk evenDiff a) + residue (Quotient.mk evenDiff b) := by
  apply Fin.ext
  change ((a+b)%2).toNat = ((a%2).toNat + (b%2).toNat)%2
  omega

end MuThree.Flower
