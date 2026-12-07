import MuThree.SmallWebs
import MuThree.RedCount

namespace MuThree.SmallWebs
open MixedHom BinaryGeometry.Pairing Double.Diagram

/-- Generic inputs, on any ribbon web with a paired collection of faces.
The graded-rank law refers to the bracket of the actual glued diagram.
Reflection acts on prefoams and tests. Robert's rational evaluation is
stated term by term for all orientation masks of the induced red graph.
The input specifies neither number of fitting orientations nor any
integral generator for a chosen web. -/
structure FoamInterpretation where
  hom : Web → IntegralPair
  i : ∀ w, State (hom w).inclusion
  p : ∀ w, State (hom w).projection
  reflect : ∀ w, Bending (hom w).inclusion (hom w).projection
  reflected : ∀ w, forward (reflect w) (i w)=p w
  closedState : Web → Presentation
  cup : ∀ w, Bending (hom w).projection (closedState w)
  closedRank : ∀ w t, planarWeb w=true → reducedMatching w=true →
    bracket 0 (mixed w)=some t → Basis (closedState w) (t.getD (0,(w.b:Int)) 0)
  sign : Web → Bool
  resolution : ∀ w, planarWeb w=true → reducedMatching w=true → minimal w=true →
    (orientations w).isEmpty=false →
    rationalize ((hom w).scalar (p w) (i w)) =
    rationalize (((List.range (2^(bonds w).length)).map (fun mask =>
      if localFits (bonds w) (quotas w) mask then (if sign w then -1 else 1) else 0)).sum)

theorem squarefree_small (c a : Int) (n : Nat) (small : n=2 ∨ n=3)
    (h : (a*(a*c)).natAbs=n) : a.natAbs=1 := by
  simp only [Int.natAbs_mul] at h
  have positive : 0<c.natAbs := by
    apply Classical.byContradiction
    intro z
    have z' : c.natAbs=0 := by omega
    simp [z'] at h
    omega
  have apos : 0<a.natAbs := by
    apply Classical.byContradiction
    intro z
    have z' : a.natAbs=0 := by omega
    simp [z'] at h
    omega
  apply Classical.byContradiction
  intro big
  have g : 2≤a.natAbs := by omega
  have := Nat.mul_le_mul g (Nat.mul_le_mul g positive)
  omega

theorem full_small (F : FoamInterpretation) (w : Web) (n : Nat)
    (small : n=2 ∨ n=3) (check : certified w n=true) :
    FullAt (F.hom w) (F.i w) (F.p w) n := by
  obtain ⟨web,paired,minimal,count,_,top⟩ := features w n check
  have nonempty : (orientations w).isEmpty=false := by
    cases q : orientations w with
    | nil => rw [q] at count; simp at count;omega
    | cons a l => rfl
  have h := rationalize_faithful (F.resolution w web paired minimal nonempty)
  change (F.hom w).scalar (F.p w) (F.i w) = _ at h
  rw [red_terms] at h
  have measured : ((F.hom w).scalar (F.p w) (F.i w)).natAbs=n := by
    change ((List.range (2^(bonds w).length)).filter (localFits (bonds w) (quotas w))).length=n at count
    rw [h,count]
    cases F.sign w <;> simp
  cases hb : bracket 0 (mixed w) with
  | none => simp [monic,hb] at top
  | some t =>
    have one : t.getD (0,(w.b:Int)) 0=1 := by
      simp [monic,hb] at top
      exact top.1
    have B := pullBasis (F.cup w) (F.closedRank w t web paired hb)
    rw [one] at B
    let A := pullBasis (F.reflect w) B
    let a := index _ A (F.i w)
    have same : index _ B (F.p w)=a := by
      change B.coord (F.p w) 0=B.coord (forward (F.reflect w) (F.i w)) 0
      rw [F.reflected]
    have factor : (F.hom w).scalar (F.p w) (F.i w) =
        a*(a*((F.hom w).scalar (basisVector _ B) (basisVector _ A))) := by
      calc (F.hom w).scalar (F.p w) (F.i w) =
          (F.hom w).scalar (scale _ (index _ B (F.p w)) (basisVector _ B))
            (scale _ a (basisVector _ A)) :=
              (congrArg (fun q => (F.hom w).scalar q (F.i w)) (factor_basis _ B (F.p w))).trans
                (congrArg ((F.hom w).scalar _) (factor_basis _ A (F.i w)))
        _ = _ := by rw [(F.hom w).left,(F.hom w).right,same]
    have unit := squarefree_small _ a n small (factor ▸ measured)
    exact full_of_indices _ A B _ _ _ unit (same ▸ unit) measured

theorem ring_and_theta (F : FoamInterpretation) :
    FullAt (F.hom flower) (F.i flower) (F.p flower) 2 ∧
    FullAt (F.hom theta) (F.i theta) (F.p theta) 3 :=
  ⟨full_small _ _ _ (Or.inl rfl) flower_certificate,
    full_small _ _ _ (Or.inr rfl) theta_certificate⟩

end MuThree.SmallWebs
