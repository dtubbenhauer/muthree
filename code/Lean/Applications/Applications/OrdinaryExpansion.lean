import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Tactic

/-! §3F.3. The deduction of short positive words from ordinary symmetric
Cayley graph expansion. The generators act in the finite group itself. -/
namespace MuThree.PositiveExpansion

variable {G : Type*} [Group G]

noncomputable def shift (g : G) (A : Finset G) := A.map (Equiv.mulLeft g).toEmbedding

theorem mem_shift {g x : G} {A : Finset G} : x∈shift g A ↔ ∃a∈A,g*a=x := by
  exact Finset.mem_map

theorem shift_card (g : G) (A : Finset G) : (shift g A).card=A.card := Finset.card_map _

noncomputable def boundary (g : G) (A : Finset G) : Nat := by
  classical
  exact (shift g A \ A).card

theorem inverse_boundary (g : G) (A : Finset G) : boundary g⁻¹ A=boundary g A := by
  classical
  have eq : shift g (shift g⁻¹ A \ A)=A \ shift g A := by
    ext x
    simp only [mem_shift,Finset.mem_sdiff]
    constructor
    · rintro ⟨a,⟨⟨b,hb,rfl⟩,no⟩,rfl⟩
      simp only [mul_inv_cancel_left]
      refine ⟨hb,?_⟩
      rintro ⟨v,hv,rfl⟩;simp_all
    · rintro ⟨h,miss⟩
      refine ⟨g⁻¹*x,⟨⟨x,h,rfl⟩,?_⟩,by simp⟩
      exact fun bad=>miss ⟨_,bad,by simp⟩
  have sizes := congrArg Finset.card eq
  rw [shift_card,Finset.card_sdiff_comm (shift_card g A).symm] at sizes
  exact sizes

noncomputable def step (U D : G) (A : Finset G) : Finset G := by
  classical
  exact A ∪ shift U A ∪ shift D A

theorem step_contains (U D : G) (A : Finset G) : A⊆step U D A := by
  classical
  intro x hx;simp [step,hx]

/-- Standard undirected edge-isoperimetric expansion, counting directed
boundary edges for U, D and their inverses. A common positive integer
B bounds the reciprocal expansion constant. -/
def Expands [Fintype G] (U D : G) (B : Nat) : Prop :=
  ∀A : Finset G, 2*A.card≤Fintype.card G →
    A.card≤B*(boundary U A+boundary U⁻¹ A+boundary D A+boundary D⁻¹ A)

theorem step_growth [Fintype G] (U D : G) (B : Nat) (exp : Expands U D B) (A : Finset G)
    (small : 2*A.card≤Fintype.card G) : A.card≤4*B*((step U D A).card-A.card) := by
  classical
  have left : shift U A⊆step U D A := by intro x hx;simp [step,hx]
  have right : shift D A⊆step U D A := by intro x hx;simp [step,hx]
  have bound (g : G) (incl : shift g A⊆step U D A) :
      boundary g A≤(step U D A).card-A.card := by
    rw [←Finset.card_sdiff (step_contains U D A)]
    exact Finset.card_le_card (fun x hx=>Finset.mem_sdiff.mpr ⟨incl (Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hx).2⟩)
  have u := bound _ left
  have d := bound _ right
  have symBound := exp A small
  rw [inverse_boundary,inverse_boundary] at symBound
  have totalBound : boundary U A+boundary U A+boundary D A+boundary D A≤4*((step U D A).card-A.card) := by omega
  exact le_trans symBound (by simpa [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using Nat.mul_le_mul_left B totalBound)

noncomputable def ball (U D : G) : Nat→Finset G
  | 0 => {1}
  | n+1 => step U D (ball U D n)

def evaluate (U D : G) : List Bool→G
  | [] => 1
  | b::bs => (if b then U else D)*evaluate U D bs

theorem evaluate_append (U D : G) (a b : List Bool) : evaluate U D (a++b)=evaluate U D a*evaluate U D b := by
  induction a with
  | nil => simp [evaluate]
  | cons x xs ih => simp [evaluate,ih,mul_assoc]

theorem words (U D : G) (g : G) (n : Nat) (inside : g∈ball U D n) :
    ∃w : List Bool,w.length≤n ∧ evaluate U D w=g := by
  classical
  induction n generalizing g with
  | zero =>
    have eq : g=1 := by simpa [ball] using inside
    exact ⟨[],by simp,eq.symm⟩
  | succ n ih =>
    simp only [ball,step,Finset.mem_union,mem_shift] at inside
    rcases inside with (old | ⟨a,ha,rfl⟩) | ⟨a,ha,rfl⟩
    · obtain ⟨w,h,z⟩ := ih g old;exact ⟨w,by omega,z⟩
    · obtain ⟨w,h,z⟩ := ih a ha;exact ⟨true::w,by simp;omega,by simp [evaluate,z]⟩
    · obtain ⟨w,h,z⟩ := ih a ha;exact ⟨false::w,by simp;omega,by simp [evaluate,z]⟩

private theorem doubles (s : Nat→Nat) (C M : Nat) (positive : 0<C) (mono : Monotone s)
    (grow : ∀n, 2*s n≤M → s n≤C*(s (n+1)-s n)) (n : Nat) (small : 2*s (n+C)≤M) :
    2*s n≤s (n+C) := by
  have bound (j : Nat) (hj : j≤C) : j*s n≤C*(s (n+j)-s n) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have a := ih (by omega)
      have lim := mono (show n+j≤n+C by omega)
      have b := grow (n+j) (by omega)
      have lower := mono (show n≤n+j by omega)
      have middle := mono (show n+j≤n+j+1 by omega)
      have diff : s (n+(j+1))-s n=(s (n+j)-s n)+(s (n+j+1)-s (n+j)) := by rw [←Nat.add_assoc];omega
      rw [diff,Nat.mul_add,Nat.add_mul,Nat.one_mul];omega
  have full := bound C (le_refl _)
  have e := Nat.le_of_mul_le_mul_left full positive
  have rising := mono (show n≤n+C by omega)
  omega

theorem half_ball [Fintype G] (U D : G) (B t : Nat) (hp : 0<B) (exp : Expands U D B)
    (rank : Fintype.card G<2^t) : Fintype.card G<2*(ball U D ((4*B)*t)).card := by
  let C := 4*B
  let s := fun j=>(ball U D j).card
  have mono : Monotone s := monotone_nat_of_le_succ (fun n=>Finset.card_le_card (step_contains _ _ _))
  have growth (j) : 2*s j≤Fintype.card G → s j≤C*(s (j+1)-s j) := step_growth U D B exp _
  have block (j : Nat) (small : 2*s (C*j)≤Fintype.card G) : 2^j≤s (C*j) := by
    induction j with
    | zero => simp [s,ball]
    | succ j ih =>
      rw [Nat.mul_succ] at small ⊢
      have rise := mono (show C*j≤C*j+C by omega)
      have early := ih (by omega)
      have dbl := doubles s C _ (by dsimp [C];omega) mono growth (C*j) small
      rw [Nat.pow_succ];omega
  by_contra h
  have small : 2*s (C*t)≤Fintype.card G := by exact Nat.le_of_not_lt h
  have a := block t small
  omega

/-- The positive ball meets the translate of its inverse, giving a path of
positive letters to every target in twice the one-sided radius. -/
theorem positive_diameter [Fintype G] (U D g : G) (B t : Nat) (hp : 0<B) (exp : Expands U D B)
    (rank : Fintype.card G<2^t) :
    ∃w : List Bool,w.length≤2*((4*B)*t) ∧ evaluate U D w=g := by
  classical
  let n := (4*B)*t
  let A := ball U D n
  let partners := A.map ((Equiv.inv G).trans (Equiv.mulLeft g)).toEmbedding
  have big := half_ball U D B t hp exp rank
  change Fintype.card G<2*A.card at big
  have same : partners.card=A.card := Finset.card_map _
  have both : (A∩partners).Nonempty := by
    apply Finset.card_pos.mp
    have split := Finset.card_union_add_card_inter A partners
    have cap := Finset.card_le_univ (A∪partners)
    omega
  obtain ⟨x,proof⟩ := both
  rcases Finset.mem_inter.mp proof with ⟨hx,other⟩
  obtain ⟨y,hy,form⟩ := Finset.mem_map.mp other
  change g*y⁻¹=x at form
  obtain ⟨a,ha,v⟩ := words U D x n hx
  obtain ⟨b,hb,z⟩ := words U D y n hy
  exact ⟨a++b,by rw [List.length_append];change _≤2*n;omega,by rw [evaluate_append,v,z,←form];group⟩

end MuThree.PositiveExpansion
