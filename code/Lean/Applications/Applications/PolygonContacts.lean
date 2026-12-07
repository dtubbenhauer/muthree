import Applications.PolygonRibbon

/-! The actual red contacts in the trivalent core, and the component
relation after they are smoothed. The endpoint of a glued side is in the
opposite place in the second polygon. These identifications generate
exactly one connected circuit at each vertex. -/
noncomputable section
namespace MuThree.Application.Polygon
open BinaryGeometry BinaryGeometry.Web BinaryGeometry.PrismCut BinaryGeometry.PrismFold

theorem free_across {n} (T : Dissection n) (t : ℕ) (s : Side T.excess)
    (unused : ∀j : Fin n,j.val<t → s≠T.parent j ∧ s≠childSide j) :
    (stage T t).partner (.inner s,.across)=(.outer s,.across) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have prev := ih (fun j l=>unused j (by omega))
    rw [stage]
    split
    · rename_i ht
      have yes := unused ⟨t,ht⟩ (by simp)
      simp [joinAt,prev,left,right,yes.1,yes.2]
    · exact prev

theorem outside_across {n} (T : Dissection n) (t : ℕ) (s : Side T.excess)
    (unused : ∀j : Fin n,j.val<t → s≠T.parent j ∧ s≠childSide j) :
    (stage T t).partner (.outer s,.across)=(.inner s,.across) := by
  have live : (stage T t).live (.inner s)=true := by simp [available,left,right]
  have eqn := (paired_stage T t (.inner s,.across) live).2
  rwa [free_across T t s unused] at eqn

theorem glued_across {n} (T : Dissection n) (j : Fin n) (t : ℕ) (active : j.val<t) :
    (stage T t).partner (.inner (T.parent j),.across)=(.inner (childSide j),.across) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [stage]
    split
    · rename_i ht
      by_cases old : j.val<t
      · simp [joinAt,ih old,left,right]
      · have id : (⟨t,ht⟩ : Fin n)=j := Fin.ext (by change t=j.val; omega)
        have freeParent : ∀a : Fin n,a.val<t → T.parent j≠T.parent a ∧ T.parent j≠childSide a := by
          intro a l
          exact ⟨fun e=>by have := T.distinct e; omega,T.free _ _⟩
        have freeChild : ∀a : Fin n,a.val<t → childSide (e:=T.excess) j≠T.parent a ∧
              childSide (e:=T.excess) j≠childSide a := by
          intro a l
          refine ⟨Ne.symm (T.free _ _),?_⟩
          intro e
          have q := congrArg (fun s : Side T.excess=>s.1.val) e
          change j.val+1=a.val+1 at q
          omega
        simp [id,joinAt,left,right,free_across T t _ freeParent,flipPort,
          outside_across T t _ freeChild]
    · exact ih (by have := j.isLt;omega)

def tail {n} (T : Dissection n) : Hub T → Seed T
  | .inner s => origin T s
  | .outer s => origin T (step s)

theorem actual_contact {n} (T : Dissection n) (e : ActualEdge T) :
    ((stage T n).partner (.inner e.val,.across)).2=.across ∧
    tail T ((stage T n).partner (.inner e.val,.across)).1=(endpoints T e).2 := by
  by_cases internal : ∃j,e.val=T.parent j
  · obtain ⟨j,h⟩ := internal
    simp [h,glued_across T j n j.isLt,tail,endpoints,shared_start]
  · have free : ∀j : Fin n,j.val<n → e.val≠T.parent j ∧ e.val≠childSide j :=
      fun j _=>⟨fun eqn=>internal ⟨j,eqn⟩,e.property _⟩
    simp [free_across T n _ free,tail,endpoints]

/-- At a chord, the two smooth continuations of its red
edge join the starting corner on either bank to the ending corner on
the other. At a boundary side the same relation runs onto the outer rim. -/
inductive Smooth {n} (T : Dissection n) : Side T.excess → Side T.excess → Prop where
  | first (j : Fin n) : Smooth T (childSide j) (step (T.parent j))
  | last (j : Fin n) : Smooth T (rimStart T j) (T.parent j)

private theorem origin_path {n} (T : Dissection n) (s : Side T.excess) :
    Relation.EqvGen (Smooth T) s (origin T s).val := by
  induction s using origin.induct T with
  | case1 s hs => rw [origin,dif_pos hs];exact .refl _
  | case2 s hs j zero rec =>
    rw [origin,dif_neg hs,if_pos zero]
    have c : child j=s.1 := child_previous ..
    have eqn : s=childSide j := Sigma.ext c.symm ((Fin.heq_ext_iff (congrArg (size T.excess) c.symm)).mpr zero)
    exact .trans _ _ _ (eqn ▸ Relation.EqvGen.rel _ _ (Smooth.first j)) rec
  | case3 s hs j nonzero rec =>
    rw [origin,dif_neg hs,if_neg nonzero]
    have c : child j=s.1 := child_previous ..
    have one : s.2.val=1 := by omega
    have eqn : s=rimStart T j := Sigma.ext c.symm ((Fin.heq_ext_iff (congrArg (size T.excess) c.symm)).mpr one)
    exact .trans _ _ _ (eqn ▸ Relation.EqvGen.rel _ _ (Smooth.last j)) rec

theorem same_smoothed_corner {n} (T : Dissection n) (s r : Side T.excess) :
    Relation.EqvGen (Smooth T) s r ↔ origin T s=origin T r := by
  constructor
  · intro h
    induction h with
    | rel _ _ h => cases h with
                   | first j => exact shared_start T j
                   | last j => exact shared_end T j
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro eqn
    have left := origin_path T s
    have right := origin_path T r
    rw [eqn] at left
    exact .trans _ _ _ left (.symm _ _ right)

theorem one_rim_at_corner {n} (T : Dissection n) (s : Side T.excess) :
    ∃! r : Exposed T, Relation.EqvGen (Smooth T) s r.val := by
  have v (r : Exposed T) : (outerCorner T r)=origin T r.val := rfl
  refine ⟨(outerCorner T).symm (origin T s),?_,?_⟩
  · apply (same_smoothed_corner T _ _).mpr
    rw [←v,Equiv.apply_symm_apply]
  · intro z hz
    apply (outerCorner T).injective
    rw [v,Equiv.apply_symm_apply]
    exact ((same_smoothed_corner _ _ _).mp hz).symm

end MuThree.Application.Polygon
