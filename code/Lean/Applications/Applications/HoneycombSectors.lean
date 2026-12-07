import Applications.UndeformedSectors
import MuThree.HoneycombFlowerIso

noncomputable section
namespace MuThree.Application.DeformedFlower
open Honeycomb Honeycomb.Patches Packing SmallWebs
open scoped Polynomial

private theorem bounds {L : ℕ} (g : Hex L) :
    -(L:ℤ)≤g.val.1 ∧ g.val.1≤L ∧ -(L:ℤ)≤g.val.2 ∧ g.val.2≤L := by
  obtain ⟨large,h⟩ := g.property
  dsimp [inDisk] at h
  omega

def siteCoords (L : ℕ) (g : Hex L) : Fin (2*L+1) × Fin (2*L+1) :=
  (⟨(g.val.1+L).toNat,by have := bounds g; omega⟩,
   ⟨(g.val.2+L).toNat,by have := bounds g; omega⟩)
theorem siteCoords_injective (L : ℕ) : Function.Injective (siteCoords L) := by
  intro g j eqn
  have x := congrArg (fun t : Fin (2*L+1) × Fin (2*L+1) => t.1.val) eqn
  have y := congrArg (fun t : Fin (2*L+1) × Fin (2*L+1) => t.2.val) eqn
  change (g.val.1+L).toNat=(j.val.1+L).toNat at x
  change (g.val.2+L).toNat=(j.val.2+L).toNat at y
  have := bounds g
  have hj := bounds j
  exact Subtype.ext (Prod.ext (by omega) (by omega))

noncomputable instance hexFinite (L : ℕ) : Fintype (Hex L) := Fintype.ofInjective _ (siteCoords_injective L)
noncomputable instance hexEq (L : ℕ) : DecidableEq (Hex L) := Classical.decEq _

/-- The actual coloring space for every signed site in H_L, expressed
in the same coordinates used by the matrix-unit decomposition. -/
def physicalFiber (L : ℕ) : Fiber (Hex L) L ≃ States (Finset.univ : Finset (Hex L)) where
  toFun f i := cut (hex_on_disk L) f i.val
  invFun f := glue (fun a => f ⟨a,Finset.mem_univ _⟩)
  left_inv f := (entire_packing L).1 f
  right_inv p := by
    funext i
    exact congrFun ((entire_packing L).2 (fun a => p ⟨a,Finset.mem_univ _⟩)) i.val

/-- The two colors match on the same two legs paired in the original
one-flower integral foam calculation, at every translated physical site. -/
theorem physical_matching {L : ℕ} (g : Hex L) (i : Fin 6) (b : Bool) :
    SmallWebs.matching SmallWebs.flower (FlowerIso.raw (FlowerIso.leg (i,b)))=
      FlowerIso.raw (FlowerIso.leg (i,!b)) ∧
    periodic (shift (origin g) (terminal (i,b)))=periodic (shift (origin g) (terminal (i,!b))) := by
  refine ⟨(FlowerIso.retraction_ports i b).1,?_⟩
  rw [translated_periodic _ _ (periodic_term (i,b)).2,translated_periodic _ _ (periodic_term (i,!b)).2,
    (FlowerIso.retraction_ports i b).2]

def mask (L : ℕ) (choice : Hex L → Bool) :=
  (Finset.univ : Finset (Hex L)).toList.map (fun a => (a,choice a))

theorem mask_nodup (L : ℕ) (choice : Hex L → Bool) : ((mask L choice).map Prod.fst).Nodup := by
  rw [mask,List.map_map]
  change (List.map id (Finset.univ : Finset (Hex L)).toList).Nodup
  simpa using (Finset.univ : Finset (Hex L)).nodup_toList

/-- Lemma 5A.1 for any subset of the entire signed packing. The first
coordinate gives the dictionary from the geometric fixed-exterior fiber;
the second asserts nonvanishing of the ordinary c=0 foam coordinate. -/
theorem every_ordinary_sector {K A B : Type} [Field K] [CharZero K] [Ring A] [Algebra K A]
    [Algebra K[X] A] [Fintype B] (L : ℕ) (F : FoamInterpretation) (H : Composition K F)
    (G : Exterior (I:=Hex L) F H) (S : Gluing F H G Finset.univ A) (basis : _root_.Basis B K[X] A)
    (choice : Hex L → Bool) :
    Nonempty (Fiber (Hex L) L ≃ States (Finset.univ : Finset (Hex L))) ∧
    ∃i, (basis.repr (packed S (mask L choice)) i).coeff 0≠0 :=
  ⟨⟨physicalFiber L⟩,ordinary_sector S basis _ (mask_nodup L choice) (fun _ _ => Finset.mem_univ _)⟩

end MuThree.Application.DeformedFlower
