import MuThree.BinaryGeometryWebFaces

/-! ## The two pigments on the sewn polygon corners

Number every polygon cyclically. Alternate the colors along each list of
sides and flip the starting color at the left cap and all the ears. At a
rung or ear chord the two incidents then give opposite colors at their
starting points; the assignments descend to the quotient of corners.
-/
namespace MuThree.BinaryGeometry.PolygonPigment
open MuThree.BinaryGeometry.Cells MuThree.BinaryGeometry.Disk MuThree.BinaryGeometry.Web

def offset : Face → Bool
  | .left | .ear _ _ => true
  | .right | .base _ => false

def paint (p : Layout) (s : Side p) := xor (offset s.val.1) (s.val.2%2==1)

private theorem next_flips (p : Layout) (s : Side p) : paint p ((binary p).next s) = !(paint p s) := by
  obtain ⟨⟨f,i⟩,hf,hi⟩ := s
  change xor (offset f) (advance (p.size f) i % 2 == 1) = !(xor (offset f) (i % 2 == 1))
  cases f <;> simp only [advance, Layout.size,offset] at * <;>
    split <;> simp_all <;> by_cases parity : i%2=1 <;> simp_all <;> omega

private theorem different_banks (p : Layout) (j : Join) (hj : p.validJoin j) :
    paint p ⟨locate p j false,locate_valid p j hj false⟩ =
      !(paint p ⟨locate p j true,locate_valid p j hj true⟩) := by
  have positive := p.nonempty
  cases j with
  | rung j =>
    by_cases l : j=0 <;> by_cases r : j=p.gaps <;> simp_all [locate,paint,offset] <;> omega
  | ear g k => simp [locate,paint,offset]

private theorem mate_flips (p : Layout) (s : Side p) (h : (binary p).glued s) :
    paint p ((binary p).mate s) = !(paint p s) := by
  cases eq : owner p s.val.1 s.val.2 with
  | none => simp [binary,isGlued,eq] at h
  | some jb =>
    obtain ⟨j,b⟩ := jb
    have spec := owner_spec p s j b eq
    have diff := different_banks p j spec.1
    have here : paint p s = paint p ⟨locate p j b, locate_valid p j spec.1 b⟩ :=
      congrArg (paint p) (Subtype.ext spec.2.symm)
    have mateHere : (binary p).mate s = ⟨locate p j (!b),locate_valid p j spec.1 (!b)⟩ := by
      change mate p s=_
      unfold mate
      split <;> simp_all <;> grind
    rw [mateHere,here]
    cases b
    · simp [diff]
    · exact diff

def cornerColor (p : Layout) : Disk.Vertex (binary p) → Bool :=
  Quot.lift (paint p) (by
    intro i j rel
    cases rel with
    | along glued => simp [next_flips,mate_flips p _ glued])

theorem adjacent_colors (p : Layout) (d : Disk.Dart (binary p)) :
    cornerColor p ((sewn (binary p)).tail d) ≠
      cornerColor p ((sewn (binary p)).tail ((sewn (binary p)).reverse d)) := by
  cases d with
  | inside i =>
    by_cases h : (binary p).glued i
    · simpa [Disk.Cells.reverse,sewn,Disk.Cells.tail,cornerColor,h] using
        show paint p i ≠ paint p ((binary p).mate i) by simp [mate_flips p i h]
    · simpa [Disk.Cells.reverse,sewn,Disk.Cells.tail,cornerColor,h] using
        show paint p i ≠ paint p ((binary p).next i) by simp [next_flips]
  | rim x =>
    change paint p ((binary p).next x.val) ≠ paint p x.val
    simp [next_flips]

def hubColor (p : Layout) (d : Disk.Dart (binary p)) :=
  cornerColor p ((sewn (binary p)).tail d)

theorem web_colors (p : Layout) (h : HalfEdge (Disk.Dart (binary p))) :
    hubColor p h.1 ≠ hubColor p ((sewn (binary p)).partner h).1 := by
  rcases h with ⟨i,dir⟩
  cases dir with
  | across => exact adjacent_colors p i
  | forward =>
    change cornerColor p ((sewn _).tail i) ≠ cornerColor p ((sewn _).tail ((sewn _).next i))
    rw [(sewn _).endpoint]
    exact adjacent_colors p _
  | backward =>
    change cornerColor p ((sewn _).tail i) ≠ cornerColor p ((sewn _).tail ((sewn _).prev i))
    simpa [←(sewn (binary p)).endpoint ((sewn _).prev i), (sewn _).next_prev] using
      Ne.symm (adjacent_colors p ((sewn _).prev i))

end MuThree.BinaryGeometry.PolygonPigment
