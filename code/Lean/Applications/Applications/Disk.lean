import MuThree.SpiderDegrees
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

noncomputable section
namespace MuThree.Application.Disk
open Honeycomb Honeycomb.Disk

def Site (L : ℕ) := {x : Vertex // ∃ i, incident L x i}

/-- Locate each actual interior or perimeter web vertex in one of the two
orientation sheets of the bounded axial lattice. -/
def position (L : ℕ) (x : Site L) : Bool × Fin (2*L+2) × Fin (2*L+2) :=
  (x.val.down, ⟨(x.val.u+L+1).toNat,by
    obtain ⟨i,hi⟩ := x.property
    have := vertex_box _ _ _ hi
    omega⟩, ⟨(x.val.v+L+1).toNat,by
    obtain ⟨i,hi⟩ := x.property
    have := vertex_box _ _ _ hi
    omega⟩)

theorem position_injective (L : ℕ) : Function.Injective (position L) := by
  intro x y eqn
  have d := congrArg Prod.fst eqn
  have u := congrArg (fun a : Bool × Fin (2*L+2) × Fin (2*L+2) => a.2.1.val) eqn
  have v := congrArg (fun a : Bool × Fin (2*L+2) × Fin (2*L+2) => a.2.2.val) eqn
  obtain ⟨i,hi⟩ := x.property
  obtain ⟨j,hj⟩ := y.property
  have a := vertex_box _ _ _ hi
  have b := vertex_box _ _ _ hj
  change x.val.down=y.val.down at d
  change (x.val.u+L+1).toNat=(y.val.u+L+1).toNat at u
  change (x.val.v+L+1).toNat=(y.val.v+L+1).toNat at v
  have hu : x.val.u=y.val.u := by omega
  have hv : x.val.v=y.val.v := by omega
  apply Subtype.ext
  cases x with | mk x _ => cases y with | mk y _ => cases x; cases y; simp_all

noncomputable instance sitesFinite (L : ℕ) : Fintype (Site L) :=
  Fintype.ofInjective _ (position_injective L)

theorem site_count (L : ℕ) : Fintype.card (Site L) ≤ 2*(2*L+2)^2 := by
  simpa [pow_two,Nat.mul_assoc] using Fintype.card_le_of_injective _ (position_injective L)

/-- The two sheets meet at their legs. Each fork is indexed by a negative
boundary port; 'Disk.complete' and 'Disk.port_distinct' identify these
with three sides each of length L+1. -/
abbrev DoubleSites (L : ℕ) := Bool × Site L
abbrev ForkedSites (L : ℕ) := Bool × (Site L ⊕ (Fin 3 × Fin (L+1)))

theorem double_count (L : ℕ) :
    Fintype.card (DoubleSites L) ≤ 4*(2*L+2)^2+6*(L+1) := by
  have := site_count L
  simp [DoubleSites]
  omega

theorem forked_count (L : ℕ) :
    Fintype.card (ForkedSites L) ≤ 4*(2*L+2)^2+6*(L+1) := by
  have := site_count L
  simp [ForkedSites]
  omega

theorem forked_shift (L : ℕ) (j s : ℤ) (b : ℕ)
    (h : SpiderDegrees.Term (Fintype.card (ForkedSites L)) 0 j)
    (legs : b≤9*(L+1)) (cal : 2*(s.natAbs:ℤ)≤j+b) :
    s.natAbs≤32*(L+1)^2 :=
  SpiderDegrees.disk_shift_bound _ _ _ _ _ h (forked_count L) legs cal

end MuThree.Application.Disk
