import MuThree.BinaryGeometryPhysicalMinimal

/-! Connectivity of the open web, including its subdivisions and individual
boundary endpoints. The proof follows actual half-edge partners before and
after inserting the marked rim vertices. -/
namespace MuThree.BinaryGeometry.Connected
open BinaryRail MuThree.BinaryGeometry.Cells MuThree.BinaryGeometry.Web MuThree.BinaryGeometry.Disk
open MuThree.BinaryGeometry.Matching MuThree.BinaryGeometry.FoamSites MuThree.BinaryGeometry.MixedClosure
open MuThree.BinaryGeometry.Rim

inductive Node (p : Layout) where
  | core (d : Hub p) | branch (l : Leg p) | leaf (l : Leg p)

inductive Adjacent (p : Layout) : Node p → Node p → Prop where
  | unchanged (h : CoreFlag p) (unmarked : cornerAt p h=none) : Adjacent p (.core h.1) (.core ((sewn _).partner h).1)
  | exterior (l : Leg p) : Adjacent p (.core (outerPort p l).1) (.branch l)
  | middle (l : Leg p) : Adjacent p (.branch l) (.branch (matching l))
  | pendant (l : Leg p) : Adjacent p (.branch l) (.leaf l)

inductive Reach (p : Layout) : Node p → Node p → Prop where
  | refl (a) : Reach p a a
  | edge {a b} : Adjacent p a b → Reach p a b
  | symm {a b} : Reach p a b → Reach p b a
  | trans {a b d} : Reach p a b → Reach p b d → Reach p a d

theorem core_move (p : Layout) (h : CoreFlag p) : Reach p (.core h.1) (.core ((sewn _).partner h).1) := by
  cases eq : cornerAt p h with
  | none => exact .edge (.unchanged _ eq)
  | some l =>
    rw [←recover_outer p h l eq,opposite_ports]
    exact (Reach.edge (.exterior l)).trans ((Reach.edge (.middle l)).trans (Reach.edge (.exterior (matching l))).symm)

private theorem corner_move (p : Layout) (d : Hub p) : Reach p (.core d) (.core ((sewn _).cornerStep d)) :=
  (core_move p (d,.across)).trans (core_move p ((sewn _).reverse d,.backward))

private theorem reach_corner (p : Layout) (d : Hub p) (k : Nat) : Reach p (.core d) (.core (iter (sewn _).cornerStep k d)) := by
  induction k with | zero => exact .refl _ | succ k ih => exact ih.trans (corner_move _ _)

private theorem rim_reach (p : Layout) (x y : Exposed (binary p)) : Reach p (.core (.rim x)) (.core (.rim y)) := by
  have orbit := single_exterior_rim p x y
  induction orbit with
  | start => exact .refl _
  | next h ih => exact ih.trans (core_move p (.rim _,.forward))
  | prev h ih => exact ih.trans (core_move p (.rim _,.backward))

private theorem to_hub (p : Layout) (v : Node p) : ∃ d, Reach p v (.core d) := by
  cases v with
  | core d => exact ⟨_,.refl _⟩
  | branch l => exact ⟨_,(Reach.edge (.exterior l)).symm⟩
  | leaf l => exact ⟨_,(Reach.edge (.pendant l)).symm.trans (Reach.edge (.exterior l)).symm⟩

theorem web_connected (p : Layout) (u v : Node p) : Reach p u v := by
  obtain ⟨d,toD⟩ := to_hub p u; obtain ⟨d',toD'⟩ := to_hub p v
  have toRim (s : Hub p) : ∃ x, Reach p (.core s) (.core (.rim x)) := by
    obtain ⟨k,_,x,e⟩ := every_corner_meets_rim (binary p) s
    exact ⟨x,e ▸ reach_corner p s k⟩
  obtain ⟨x,h⟩ := toRim d; obtain ⟨y,h'⟩ := toRim d'
  exact toD.trans (h.trans ((rim_reach p x y).trans (h'.symm.trans toD'.symm)))

end MuThree.BinaryGeometry.Connected
