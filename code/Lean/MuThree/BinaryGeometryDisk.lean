import MuThree.BinaryGeometryWeb

/-! ## Sewing the polygon cells along disjoint sides

Interior dart i labels one incidence of one side with one polygon cell.
Besides these incidences, each unglued side contributes its opposite
orientation in the exterior rim. Going past a glued side at a boundary
corner skips to the preceding side in the adjacent polygon. The matching
condition that glued sides are nonadjacent implies this new side is exposed.
-/

namespace MuThree.BinaryGeometry.Disk
open MuThree.BinaryGeometry.Web

structure Cells (I : Type) where
  next : I → I
  prev : I → I
  mate : I → I
  glued : I → Bool
  next_prev (i) : next (prev i) = i
  prev_next (i) : prev (next i) = i
  mate_mate (i) : mate (mate i) = i
  glued_mate (i) : glued (mate i) = glued i
  distinct_mate (i) : glued i → mate i ≠ i
  isolated_next (i) : glued i → glued (next i) = false
  isolated_prev (i) : glued i → glued (prev i) = false

abbrev Exposed (c : Cells I) := {i : I // c.glued i=false}

def Cells.rimNext (c : Cells I) (x : Exposed c) : Exposed c :=
  let j := c.prev x.val
  if h : c.glued j then ⟨c.prev (c.mate j),c.isolated_prev _ (by simpa [c.glued_mate] using h)⟩
  else ⟨j,by simpa using h⟩

def Cells.rimPrev (c : Cells I) (x : Exposed c) : Exposed c :=
  let j := c.next x.val
  if h : c.glued j then ⟨c.next (c.mate j),c.isolated_next _ (by simpa [c.glued_mate] using h)⟩
  else ⟨j,by simpa using h⟩

theorem rimNext_prev (c : Cells I) (x : Exposed c) : c.rimNext (c.rimPrev x)=x := by
  apply Subtype.ext
  by_cases h : c.glued (c.next x.val) <;>
    simp [Cells.rimNext, Cells.rimPrev, h, c.prev_next,
      c.glued_mate, c.mate_mate, x.property]

theorem rimPrev_next (c : Cells I) (x : Exposed c) : c.rimPrev (c.rimNext x)=x := by
  apply Subtype.ext
  by_cases h : c.glued (c.prev x.val) <;>
    simp [Cells.rimNext, Cells.rimPrev, h, c.next_prev,
      c.glued_mate, c.mate_mate, x.property]

inductive Dart (c : Cells I) where
  | inside (i : I)
  | rim (x : Exposed c)

/-- The initial endpoint of an oriented glued side coincides with the
terminal endpoint of the same side in its opposite incident polygon. -/
inductive Ident (c : Cells I) : I → I → Prop where
  | along (i : I) (glued : c.glued i) : Ident c i (c.next (c.mate i))

abbrev Vertex (c : Cells I) := Quot (Ident c)

def Cells.reverse (c : Cells I) : Dart c → Dart c
  | .inside i => if h : c.glued i then .inside (c.mate i) else .rim ⟨i,by simpa using h⟩
  | .rim x => .inside x.val

def Cells.step (c : Cells I) : Dart c → Dart c
  | .inside i => .inside (c.next i)
  | .rim x => .rim (c.rimNext x)

def Cells.back (c : Cells I) : Dart c → Dart c
  | .inside i => .inside (c.prev i)
  | .rim x => .rim (c.rimPrev x)

def Cells.tail (c : Cells I) : Dart c → Vertex c
  | .inside i => Quot.mk _ i
  | .rim x => Quot.mk _ (c.next x.val)

theorem reverse_reverse (c : Cells I) (d : Dart c) : c.reverse (c.reverse d) = d := by
  cases d with
  | inside i =>
    by_cases h : c.glued i <;> simp [Cells.reverse,h,c.glued_mate,c.mate_mate]
  | rim x => simp [Cells.reverse,x.property]

private theorem sameEnd (c : Cells I) (i : I) (h : c.glued i) :
    (Quot.mk (Ident c) (c.next i)) = Quot.mk _ (c.mate i) := by
  have hh := Quot.sound (Ident.along (c := c) (c.mate i) (by simpa [c.glued_mate] using h))
  simpa [c.mate_mate] using hh.symm

theorem endpoint (c : Cells I) (d : Dart c) : c.tail (c.step d) = c.tail (c.reverse d) := by
  cases d with
  | inside i =>
    by_cases h : c.glued i
    · simpa [Cells.reverse,Cells.step,Cells.tail,h] using sameEnd c i h
    · simp [Cells.reverse,Cells.step,Cells.tail,h]
  | rim x =>
    by_cases h : c.glued (c.prev x.val)
    · simpa [Cells.reverse,Cells.step,Cells.tail,Cells.rimNext,h,c.next_prev]
        using (sameEnd c (c.prev x.val) h).symm
    · simp [Cells.reverse,Cells.step,Cells.tail,Cells.rimNext,h,c.next_prev]

def sewn (c : Cells I) : SideMap (Dart c) (Vertex c) where
  reverse := c.reverse
  next := c.step
  prev := c.back
  tail := c.tail
  reverse_reverse := reverse_reverse c
  prev_next d := by cases d <;> simp [Cells.step,Cells.back,c.prev_next,rimPrev_next]
  next_prev d := by cases d <;> simp [Cells.step,Cells.back,c.next_prev,rimNext_prev]
  endpoint := endpoint c

theorem cell_iter (c : Cells I) (n : Nat) (i : I) :
    iter (sewn c).next n (.inside i) = .inside (iter c.next n i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter,ih]; rfl

theorem inside_first_return (c : Cells I) (i : I) (n : Nat) :
    Period (sewn c).next (.inside i) n ↔ Period c.next i n := by
  simp [Period,cell_iter]

/-- A bounded polygon cell of a given period has exactly that same period
in the web. Its cycle cannot be shortened by side identifications. -/
theorem bounded_cell_face (c : Cells I) (i : I) (n : Nat) :
    Period (sewn c).faceStep (.inside i,.forward) n ↔ Period c.next i n :=
  (cell_period _ _ _).trans (inside_first_return c i n)

theorem corner_at_rim (c : Cells I) (x : Exposed c) :
    Period (sewn c).cornerStep (.rim x) (if c.glued (c.prev x.val) then 3 else 2) := by
  by_cases glued : c.glued (c.prev x.val)
  · simp only [glued,if_true]
    have mateGlue : c.glued (c.mate (c.prev x.val)) := by simpa [c.glued_mate] using glued
    have exposed := c.isolated_prev _ mateGlue
    have two : iter (sewn c).cornerStep 2 (.rim x) = .inside (c.rimNext x).val := by
      simp [iter, SideMap.cornerStep, sewn, Cells.reverse, Cells.back, Cells.rimNext,glued]
    refine ⟨by decide,?_,?_⟩
    · change (sewn c).cornerStep (iter (sewn c).cornerStep 2 _) = _
      rw [two]
      have h := (c.rimNext x).property
      simpa [SideMap.cornerStep,sewn,Cells.reverse,Cells.back,h] using
        congrArg Dart.rim (rimPrev_next c x)
    · intro k hk hkn
      have values : k=1 ∨ k=2 := by omega
      rcases values with rfl | rfl
      · simp [iter, SideMap.cornerStep,sewn,Cells.reverse,Cells.back]
      · simp [two]
  · simp only [Bool.not_eq_true] at glued
    simp only [glued,Bool.false_eq_true,if_false]
    refine ⟨by decide,?_,?_⟩
    · simp [iter, SideMap.cornerStep,sewn,Cells.reverse,Cells.back,Cells.rimPrev,
        c.next_prev,glued,x.property]
    · intro k hk hkn
      have eq : k=1 := by omega
      subst k
      simp [iter,SideMap.cornerStep,sewn,Cells.reverse,Cells.back]

/-- Every corner face has an exposed representative: starting on an
interior side one reaches the rim after at most two turns around a corner. -/
theorem every_corner_meets_rim (c : Cells I) (d : Dart c) :
    ∃ k ≤ 2, ∃ x, iter (sewn c).cornerStep k d = .rim x := by
  cases d with
  | rim x => exact ⟨0,by decide,x,rfl⟩
  | inside i =>
    by_cases h : c.glued i
    · have hm : c.glued (c.mate i) := by simpa [c.glued_mate] using h
      have free := c.isolated_prev _ hm
      refine ⟨2,by decide,c.rimPrev ⟨c.prev (c.mate i),free⟩,?_⟩
      simp [iter,SideMap.cornerStep,sewn,Cells.reverse,Cells.back,h,free]
    · refine ⟨1,by decide,c.rimPrev ⟨i,by simpa using h⟩,?_⟩
      simp [iter,SideMap.cornerStep,sewn,Cells.reverse,Cells.back,h]

end MuThree.BinaryGeometry.Disk
