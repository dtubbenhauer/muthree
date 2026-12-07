import Guralnick.Weights
import MuThree.NearWeight

noncomputable section
namespace MuThree.Application
open Affine Affine.Windows

/-- Roots in Mathlib's finite-sum coordinates. -/
def nearWeight (m p : ℕ) (hm : 2≤m) : Guralnick.Weights.RootLattice (2*m+1) :=
  ⟨fun i => Weight.coordinate m p i.val, by
    rw [Fin.sum_univ_def]
    exact Weight.root_lattice m p hm⟩

def Increasing {n : ℕ} (w : Window n) :=
  ∀ i : Fin (n-1), entry w ⟨i.val,by omega⟩ < entry w ⟨i.val+1,by omega⟩

theorem increasing (m : ℕ) (hm : 2≤m) : Increasing (Weight.uWindow m hm) := by
  intro i
  simp only [Weight.uWindow, Weight.increasing_window]
  exact Weight.window_order m hm i.val (by omega)

def Restricted {n p : ℕ} (wt : Fin n → ℤ) :=
  ∀ i : Fin (n-1), 0 ≤ wt ⟨i.val,by omega⟩ - wt ⟨i.val+1,by omega⟩ ∧
    wt ⟨i.val,by omega⟩ - wt ⟨i.val+1,by omega⟩ < p

def Regular {n p : ℕ} (wt : Fin n → ℤ) :=
  ∀ i j : Fin n, i<j → ¬(p:ℤ) ∣ wt i - wt j + ((j.val:ℤ)-i.val)

theorem near_restricted (m p : ℕ) (hm : 2≤m) (hp : 2*m+1<p) :
    Restricted (p:=p) (nearWeight m p hm).val := by
  intro i
  exact Weight.restricted m p hm hp i.val (by omega)

theorem near_regular (m p : ℕ) (hm : 2≤m) (hp : 2*m+1<p) :
    Regular (p:=p) (nearWeight m p hm).val := by
  intro i j h
  exact Weight.regular m p i.val j.val hm hp h (by omega)

theorem near_nonzero (m p : ℕ) (hm : 2≤m) : (nearWeight m p hm).val ≠ 0 := by
  intro h
  have h₀ := congrFun h ⟨0,by omega⟩
  have h₁ := congrFun h ⟨1,by omega⟩
  change Weight.coordinate m p 0=0 at h₀
  change Weight.coordinate m p 1=0 at h₁
  have := Weight.positive_first_difference m p hm
  omega

theorem reverse_u (m : ℕ) (hm : 2≤m) :
    right (Weight.uWindow m hm) (Perm.reverse _) = Weight.annularColumn m hm := by
  apply Window.ext_data <;> intro i
  · change (Weight.annularColumn m hm).residue.f i.rev.rev=_
    rw [Fin.rev_rev]
  · change (Weight.annularColumn m hm).winding i.rev.rev=_
    rw [Fin.rev_rev]

end MuThree.Application
