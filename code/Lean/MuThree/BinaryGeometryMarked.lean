import MuThree.BinaryGeometryExpansion

/-! ## Bounded faces after the marked-corner subdivisions

The exterior and selected sides of a marked link contribute seven and three
steps respectively. Every polygon-cell face keeps its period. In a corner
walk the rim is encountered once. The resulting period is six for every
bivalent corner, and six or eight at a trivalent corner.
-/
namespace MuThree.BinaryGeometry.Marked
open MuThree.BinaryGeometry.Web MuThree.BinaryGeometry.Disk MuThree.BinaryGeometry.Expansion
open BinaryRail

abbrev Darts (c : Disk.Cells I) := HalfEdge (Disk.Dart c)

def weight (c : Disk.Cells I) (M : Exposed c → Bool) : Darts c → Nat
  | (.rim x,.forward) => if M x then outsideRoute.length else 1
  | (.rim x,.backward) => if M (c.rimPrev x) then insideRoute.length else 1
  | _ => 1

theorem positive (c : Disk.Cells I) (M : Exposed c → Bool) (e : Darts c) :
    0 < weight c M e := by
  rcases e with ⟨e,k⟩
  cases e <;> cases k <;> simp [weight,insideRoute,outsideRoute] <;> split <;> decide

def boundaryStep (c : Disk.Cells I) (M : Exposed c → Bool) :=
  step (sewn c).faceStep (weight c M) (positive c M)

private theorem pair_cost (c : Disk.Cells I) (M : Exposed c → Bool) (d : Disk.Dart c) (n : Nat) :
    cost (sewn c).faceStep (weight c M) (d,.across) (2*n+2) =
      cost (sewn c).faceStep (weight c M) (d,.across) (2*n) + 1 +
      weight c M ((sewn c).reverse (iter (sewn c).cornerStep n d),.backward) := by
  simp only [cost, (corner_walk (sewn c) n d).1, (corner_walk (sewn c) n d).2]
  cases (iter (sewn c).cornerStep n d) <;> rfl

private theorem cell_cost (c : Disk.Cells I) (M : Exposed c → Bool) (i : I) (n : Nat) :
    cost (sewn c).faceStep (weight c M) (.inside i,.forward) n = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cost,ih,cell_walk,cell_iter]; rfl

theorem polygon_cell_period (c : Disk.Cells I) (M : Exposed c → Bool) (i : I) (n : Nat)
    (p : Period c.next i n) :
    Period (boundaryStep c M) (first _ (positive c M) (.inside i,.forward)) n := by
  have cycle := (bounded_cell_face c i n).mpr p
  simpa only [cell_cost] using expanded_period _ _ (positive c M) _ _ cycle

theorem corner_cost (c : Disk.Cells I) (M : Exposed c → Bool) (x : Exposed c) :
    let degree := if c.glued (c.prev x.val) then 3 else 2
    cost (sewn c).faceStep (weight c M) (.rim x,.across) (2*degree) =
      2*degree + (if M x then 2 else 0) := by
  have firstPair := pair_cost c M (.rim x) 0
  have second := pair_cost c M (.rim x) 1
  have third := pair_cost c M (.rim x) 2
  change cost _ _ _ 2 = cost _ _ _ 0 + 1 + 1 at firstPair
  change cost _ _ _ 4 = cost _ _ _ 2 + 1 +
    weight _ _ (c.reverse (.inside (c.prev x.val)),.backward) at second
  change cost _ _ _ 6 = cost _ _ _ 4 + 1 +
    weight _ _ (c.reverse (iter (sewn c).cornerStep 2 (.rim x)),.backward) at third
  have count2 : cost (sewn c).faceStep (weight c M) (.rim x,.across) 2 = 2 := firstPair
  by_cases glued : c.glued (c.prev x.val)
  · simp only [glued,if_true]
    have count4 : cost (sewn c).faceStep (weight c M) (.rim x,.across) 4 = 4 := by
      simpa [count2,Disk.Cells.reverse,glued,weight] using second
    have toLast : iter (sewn c).cornerStep 2 (.rim x) = .inside (c.rimNext x).val := by
      simp [iter, SideMap.cornerStep,sewn,Disk.Cells.back,Disk.Cells.reverse,Disk.Cells.rimNext,glued]
    rw [count4,toLast] at third
    have r : c.reverse (.inside (c.rimNext x).val) = .rim (c.rimNext x) := by
      simp [Disk.Cells.reverse,(c.rimNext x).property]
    rw [r] at third
    cases hm : M x <;> simpa [weight,rimPrev_next,insideRoute,hm] using third
  · have unglued : c.glued (c.prev x.val)=false := by simpa using glued
    have exposed : (⟨c.prev x.val,unglued⟩ : Exposed c) = c.rimNext x := by
      simp [Disk.Cells.rimNext,unglued]
    simp only [unglued,Bool.false_eq_true,if_false]
    cases hm : M x <;> simpa [count2,Disk.Cells.reverse,unglued,weight,exposed,rimPrev_next,insideRoute,hm] using second

theorem marked_corner_period (c : Disk.Cells I) (M : Exposed c → Bool) (x : Exposed c) :
    let degree := if c.glued (c.prev x.val) then 3 else 2
    Period (boundaryStep c M) (first _ (positive c M) (.rim x,.across))
      (2*degree + (if M x then 2 else 0)) := by
  have c0 := corner_period (sewn c) (.rim x) _ (corner_at_rim c x)
  have full := expanded_period _ _ (positive c M) _ _ c0
  rw [corner_cost] at full
  exact full

/-- The chosen end of a bottom-marked rung is its lower endpoint. For a top
hexagon its doubled-outdegree end is X. At a boundary corner x we encounter
the terminal endpoint of the preceding interior side. -/
def marks (p : Cells.Layout) (x : Exposed (Cells.binary p)) : Bool :=
  let s := (Cells.prev p x.val).val
  match Cells.owner p s.1 s.2 with
  | none => true
  | some (.rung _,right) => !right
  | some (.ear _ _,ear) => ear

theorem bivalent_marked (p : Cells.Layout) (x : Exposed (Cells.binary p))
    (h : (Cells.binary p).glued ((Cells.binary p).prev x.val) = false) :
    marks p x = true := by
  let s := (Cells.prev p x.val).val
  change (Cells.owner p s.1 s.2).isSome=false at h
  change (match Cells.owner p s.1 s.2 with
          | none => true | some (.rung _, r) => !r | some (.ear _ _,r) => r) = true
  cases eq : Cells.owner p s.1 s.2 <;> simp_all

theorem binary_marked_corner (word : List Move) (x : Exposed (Cells.binary (Cells.ofWord word))) :
    let p := Cells.ofWord word
    let c := Cells.binary p
    let d := first _ (positive c (marks p)) (.rim x,.across)
    Period (boundaryStep c (marks p)) d 6 ∨ Period (boundaryStep c (marks p)) d 8 := by
  let p := Cells.ofWord word
  let c := Cells.binary p
  have q := marked_corner_period c (marks p) x
  by_cases g : c.glued (c.prev x.val)
  · cases hm : marks p x
    · left; simpa [g,hm] using q
    · right; simpa [g,hm] using q
  · have hm := bivalent_marked p x (by simpa using g)
    left
    simpa [g,hm] using q

theorem binary_marked_cell (word : List Move) (s : Cells.Side (Cells.ofWord word)) :
    let p := Cells.ofWord word
    let c := Cells.binary p
    Period (boundaryStep c (marks p)) (first _ (positive c (marks p)) (.inside s,.forward))
      (p.size s.val.1) ∧ ∃ k, p.size s.val.1 = 2*k+6 := by
  refine ⟨polygon_cell_period _ _ s _ (Cells.face_period _ _), (Cells.binary_cell_face word s).2⟩

end MuThree.BinaryGeometry.Marked
