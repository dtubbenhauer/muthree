import Applications.PolygonBoundary

/-! The computed core has real paired flags throughout the surgeries.
Its rim edges are indexed, without repetition, by the actual polygon
corners; their two ends become the digons on closing the matching. -/
noncomputable section
namespace MuThree.Application.Polygon
open BinaryGeometry BinaryGeometry.Web BinaryGeometry.PrismCut BinaryGeometry.PrismFold
open BinaryGeometry.PrismEvaluation BinaryGeometry.DigonLaw

def Paired {H} (g : Graph H) := ∀f : H×Port,g.live f.1=true →
  g.live (g.partner f).1=true ∧ g.partner (g.partner f)=f

private theorem paired_join {H} [DecidableEq H] (g : Graph H) (a b : H) (good : Appropriate g a b)
    (valid : Paired g) : Paired (joinAt g a b) := by
  obtain ⟨ha,hb,⟨side,apart,same⟩,col,diff,ac,bc⟩ := good
  have noflip (v : Bool) : v≠ !v := by cases v <;> decide
  have ops (u : Port) : flipPort (flipPort u)=u := by cases u <;> rfl
  have first (u : Port) : (g.partner (a,u)).1≠a ∧ (g.partner (a,u)).1≠b := by
    constructor
    · intro eqn; have h := ac u; rw [eqn] at h; exact noflip _ h
    · intro eqn; exact apart ((same (a,u)).trans (congrArg side eqn))
  have second (u : Port) : (g.partner (b,u)).1≠a ∧ (g.partner (b,u)).1≠b := by
    constructor
    · intro eqn; exact apart (((same (b,u)).trans (congrArg side eqn)).symm)
    · intro eqn; have h := bc u; rw [eqn] at h; exact noflip _ h
  intro f live
  obtain ⟨old,fa,fb⟩ := (show g.live f.1=true ∧ f.1≠a ∧ f.1≠b by simpa [joinAt] using live)
  obtain ⟨next,original⟩ := valid f old
  obtain ⟨u,k,full⟩ : ∃u k,g.partner f=(u,k) := ⟨_,_,rfl⟩
  rw [full] at next original
  have bne : b≠a := fun eqn=>apart (congrArg side eqn).symm
  by_cases eqn : u=a
  · subst u
    obtain ⟨alive,ret⟩ := valid (b,flipPort k) hb
    have safe := second (flipPort k)
    simp [joinAt,full,ret,ops,alive,safe,original,bne]
  · by_cases alt : u=b
    · subst u
      obtain ⟨alive,ret⟩ := valid (a,flipPort k) ha
      have safe := first (flipPort k)
      simp [joinAt,full,ret,ops,alive,safe,original,bne]
    · simp [joinAt,full,eqn,alt,next,original,fa,fb]

theorem paired_stage {n} (T : Dissection n) (t : ℕ) : Paired (stage T t) := by
  induction t with
  | zero => exact fun f _ => ⟨rfl,prism_twice _ f⟩
  | succ t ih =>
    rw [stage]; split
    · rename_i ht; exact paired_join _ _ _ (actual_cut T ⟨t,ht⟩) ih
    · exact ih

/-- On the outside, the forward port is adjacent to the start of that
cell side. On the other side of that edge it is the end of the preceding
cell side. This assertion also describes the cyclic order on the global rim. -/
def Rim {n} (T : Dissection n) (g : Graph (Hub T)) :=
  ∀s : Side T.excess,∃ y : Side T.excess,
    g.partner (.outer s,.forward)=(.outer y,.backward) ∧ origin T s=origin T (step y)

theorem rim_stage {n} (T : Dissection n) (t : ℕ) : Rim T (stage T t) := by
  induction t with
  | zero =>
    intro s
    refine ⟨back s,rfl,?_⟩
    have e := (polygons T).next_prev s
    exact congrArg (origin T) e.symm
  | succ t ih =>
    rw [stage]; split
    · rename_i ht
      let j : Fin n := ⟨t,ht⟩
      intro s
      obtain ⟨y,ey,oy⟩ := ih s
      by_cases p : y=T.parent j
      · obtain ⟨r,er,orr⟩ := ih (childSide j)
        refine ⟨r,?_,?_⟩
        · simpa [joinAt,ey,p,left,right,flipPort,j] using er
        · exact oy.trans ((congrArg (fun a=>origin T (step a)) p).trans ((shared_start T j).symm.trans orr))
      · by_cases q : y=childSide j
        · obtain ⟨r,er,orr⟩ := ih (T.parent j)
          refine ⟨r,?_,?_⟩
          · simpa [joinAt,left,right,ey,p,q,flipPort,j,Ne.symm (T.free ⟨t,ht⟩ ⟨t,ht⟩)] using er
          · rw [oy,q,next_shared,shared_end]; exact orr
        · exact ⟨y,by simp [joinAt,left,right,ey,p,q,j],oy⟩
    · exact ih

theorem exterior_live {n} (T : Dissection n) (s : Side T.excess) :
    (stage T n).live (.outer s)=true ↔ (∀j : Fin n,s≠childSide j) ∧ (∀j : Fin n,s≠T.parent j) := by
  rw [available]
  simp [left,right,and_comm,forall_and]

def outerFlag {n} (T : Dissection n) (v : Seed T) : Hub T × Port :=
  (.outer ((outerCorner T).symm v).val,.forward)

def rimPorts {n} (T : Dissection n) : Seed T × Bool → Hub T × Port
  | (v,false) => outerFlag T v
  | (v,true) => (stage T n).partner (outerFlag T v)

theorem ports_live {n} (T : Dissection n) (x : Seed T × Bool) :
    (stage T n).live (rimPorts T x).1=true := by
  have h := (exterior_live T ((outerCorner T).symm x.1).val).mpr ((outerCorner T).symm x.1).property
  cases x with
  | mk v b => cases b
              · exact h
              · exact (paired_stage T n _ h).1

theorem ports_pair {n} (T : Dissection n) (v : Seed T) (b : Bool) :
    (stage T n).partner (rimPorts T (v,b))=rimPorts T (v,!b) := by
  cases b
  · rfl
  · exact (paired_stage T n _ (ports_live T (v,false))).2

theorem ports_distinct {n} (T : Dissection n) : Function.Injective (rimPorts T) := by
  have f : Function.Injective (outerFlag T) := by
    intro x y h
    have eqn := Band.outer.inj (congrArg Prod.fst h)
    exact (outerCorner T).symm.injective (Subtype.ext eqn)
  have slot (v : Seed T) : ((stage T n).partner (outerFlag T v)).2=.backward := by
    obtain ⟨y,h,_⟩ := rim_stage T n ((outerCorner T).symm v).val
    exact congrArg Prod.snd h
  rintro ⟨x,a⟩ ⟨y,b⟩ e
  cases a <;> cases b
  · exact Prod.ext (f e) rfl
  · have h := congrArg Prod.snd e
    change Port.forward=((stage T n).partner (outerFlag T y)).2 at h
    rw [slot] at h; contradiction
  · have h := congrArg Prod.snd e
    change ((stage T n).partner (outerFlag T x)).2=Port.forward at h
    rw [slot] at h; contradiction
  · have eqn := congrArg (stage T n).partner e
    rw [ports_pair,ports_pair] at eqn
    exact Prod.ext (f eqn) rfl

end MuThree.Application.Polygon
