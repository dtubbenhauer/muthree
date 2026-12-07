import Applications.PolygonCells

/-! Leaf gluing on the actual three-port prism graph. Opposite sign and
separation are derived at each new side, also when consecutive sides
at an old corner are used in different joins. -/
noncomputable section
namespace MuThree.Application.Polygon
open BinaryGeometry BinaryGeometry.Web BinaryGeometry.PrismCut BinaryGeometry.PrismFold
open BinaryGeometry.PrismEvaluation BinaryGeometry.DigonLaw
open MuThree.PrismRungs MuThree.Prisms

private theorem new_live {n} (T : Dissection n) (j : Fin n) :
    (stage T j.val).live (left T j)=true ∧ (stage T j.val).live (right T j)=true := by
  constructor
  · apply (available ..).mpr
    intro z hz
    refine ⟨?_,?_⟩
    · intro h
      have eq := T.distinct (Band.outer.inj h)
      omega
    · exact fun h => T.free j z (Band.outer.inj h)
  · apply (available ..).mpr
    intro z hz
    refine ⟨fun h=> T.free z j (Band.outer.inj h).symm,?_⟩
    intro h
    have eq := congrArg (fun x : Side T.excess=>x.1.val) (Band.outer.inj h)
    change j.val+1=z.val+1 at eq
    omega

private theorem new_separated {n} (T : Dissection n) (j : Fin n) :
    Separated (stage T j.val) (left T j) (right T j) := by
  let which : Fin (n+1)→Bool := fun i=>decide (i=child j)
  have p (a : Fin n) (h : a.val≤j.val) : which (T.parent a).1=false := by
    have e := T.earlier a
    have ne : (T.parent a).1≠child j := by
      intro eqn
      have v := congrArg Fin.val eqn
      change (T.parent a).1.val=j.val+1 at v
      omega
    simp [which,ne]
  refine ⟨which ∘ place,?_,preserved T which _ ?_⟩
  · change which (T.parent j).1≠which (child j)
    simp [p j le_rfl,which]
  · intro a ha
    have ne : child a≠child j := by
      intro eqn
      have v := congrArg Fin.val eqn
      change a.val+1=j.val+1 at v
      omega
    rw [p a ha.le]
    simp [which,ne]

private theorem flip_preserves {H} {g : Graph H} {c cut : H→Bool}
    (proper : Colored g c) (pres : Preserves g cut) :
    Colored g (fun h => if cut h then !c h else c h) := by
  intro f
  dsimp only
  rw [proper f,←pres f]
  cases cut f.1 <;> simp

private theorem prepare {H} (g : Graph H) (a b : H) (proper : ∃c,Colored g c)
    (sep : Separated g a b) : ∃c, Colored g c ∧ c a≠c b := by
  obtain ⟨c,hc⟩ := proper
  by_cases diff : c a=c b
  · obtain ⟨cut,side,pres⟩ := sep
    refine ⟨_,flip_preserves hc pres,?_⟩
    cases ha : cut a <;> cases hb : cut b <;> simp_all
  · exact ⟨c,hc,diff⟩

private theorem colored_join {H} [DecidableEq H] (g : Graph H) {a b : H} {c : H→Bool}
    (hc : Colored g c) (diff : c a≠c b) : Colored (joinAt g a b) c := by
  intro h
  have edge := hc h
  dsimp [joinAt]
  split
  · rename_i ha
    rw [hc (b,_)]
    rw [ha] at edge
    cases x : c a <;> cases y : c b <;> cases z : c h.1 <;> simp_all
  · split
    · rename_i hb
      rw [hc (a,_)]
      rw [hb] at edge
      cases x : c a <;> cases y : c b <;> cases z : c h.1 <;> simp_all
    · exact edge

private theorem proper {n} (T : Dissection n) (t : ℕ) : ∃c,Colored (stage T t) c := by
  induction t with
  | zero => exact ⟨paint,initially_colored T⟩
  | succ t ih =>
    rw [stage]
    split
    · rename_i ht
      obtain ⟨c,h,diff⟩ := prepare _ _ _ ih (new_separated T ⟨t,ht⟩)
      exact ⟨c,colored_join _ h diff⟩
    · exact ih

theorem actual_cut {n} (T : Dissection n) (j : Fin n) :
    Appropriate (stage T j.val) (left T j) (right T j) := by
  obtain ⟨a,b⟩ := new_live T j
  have sep := new_separated T j
  obtain ⟨c,h,diff⟩ := prepare _ _ _ (proper T j.val) sep
  exact ⟨a,b,sep,c,diff,fun u=>h (_,u),fun u=>h (_,u)⟩

def perimeterSum {n} (T : Dissection n) := ((List.finRange (n+1)).map (size T.excess)).sum

theorem stage_monic {n} (T : Dissection n) (S : Spider) (E : PlanarEvaluation S)
    (t : ℕ) (ht : t≤n) : Monic (E.bracket (stage T t)) ((perimeterSum T:ℤ)-3*t) := by
  induction t with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,sub_zero]
    exact (topRules S E).prisms (polygons T) (roster T)
  | succ t ih =>
    have lt : t<n := by omega
    have prev := ih lt.le
    have next := E.tripod _ _ _ (actual_cut T ⟨t,lt⟩) _ prev
    rw [stage,dif_pos lt]
    convert next using 1 <;> push_cast <;> ring

end MuThree.Application.Polygon
