import MuThree.BinaryGeometryLevels

/-! ## Face boundaries in the corner construction (Section 3G)

Starting with the incident polygon sides in their cyclic order at a corner,
the boundary of its selected web face alternates the edges across the sides
and the links in the incident cell cycles. The exterior link at a marked
corner is replaced by a three-edge path. The shared-edge theorem computes
the adjacency relation from these ordered boundary walks.
-/

namespace MuThree.BinaryGeometry.Faces
open BinaryRail BinaryRail.Orientations MuThree.BinaryGeometry

/-- An incident nonempty cyclic list starts at the exterior sector. 'first'
is the side preceding the rim edge. The remaining sectors lie in polygon
cells. Side identifiers are global and are shared by their two corners. -/
structure Corner (Side : Type) where
  first : Side
  rest : List Side
  marked : Bool

def Corner.sides (c : Corner Side) := c.first :: c.rest

inductive WebEdge (Vertex Side : Type) where
  | across (e : Side)
  | cycleLink (corner : Vertex) (sector segment : Nat)
  deriving DecidableEq

private def innerWalk (v : Vertex) (i : Nat) :
    List Side → List (WebEdge Vertex Side)
  | [] => []
  | e :: es => .across e :: .cycleLink v i 0 :: innerWalk v (i+1) es

def boundary (v : Vertex) (c : Corner Side) : List (WebEdge Vertex Side) :=
  [.across c.first, .cycleLink v 0 0] ++
    (if c.marked then [.cycleLink v 0 1, .cycleLink v 0 2] else []) ++
    innerWalk v 1 c.rest

private theorem inner_across (v : Vertex) (i : Nat) (es : List Side) (e : Side) :
    WebEdge.across e ∈ innerWalk v i es ↔ e ∈ es := by
  induction es generalizing i with
  | nil => simp [innerWalk]
  | cons a es ih => simp [innerWalk, ih]

theorem across_mem (v : Vertex) (c : Corner Side) (e : Side) :
    WebEdge.across e ∈ boundary v c ↔ e ∈ c.sides := by
  cases c with
  | mk first rest marked =>
    cases marked <;> simp [boundary, Corner.sides, inner_across]

private theorem inner_owner (u v : Vertex) (i j k : Nat) (es : List Side)
    (mem : WebEdge.cycleLink u j k ∈ innerWalk v i es) : u = v := by
  induction es generalizing i with
  | nil => simp [innerWalk] at mem
  | cons e es ih =>
    simp [innerWalk] at mem
    grind

theorem link_owner (u v : Vertex) (c : Corner Side) (j k : Nat)
    (mem : WebEdge.cycleLink u j k ∈ boundary v c) : u = v := by
  cases c with
  | mk first rest marked =>
    cases marked <;> simp [boundary] at mem <;> grind [inner_owner]

/-- For distinct corners, the intersection of their face boundaries consists
precisely of the across-edges indexed by the original common sides. -/
theorem selected_faces_share (u v : Vertex) (different : u ≠ v)
    (cu cv : Corner Side) (e : WebEdge Vertex Side) :
    e ∈ boundary u cu ∧ e ∈ boundary v cv ↔
      ∃ s, e = .across s ∧ s ∈ cu.sides ∧ s ∈ cv.sides := by
  constructor
  · rintro ⟨hu,hv⟩
    cases e with
    | across s => exact ⟨s,rfl,(across_mem ..).mp hu,(across_mem ..).mp hv⟩
    | cycleLink x j k =>
      exact (different ((link_owner x u cu j k hu).symm.trans (link_owner x v cv j k hv))).elim
  · rintro ⟨s,rfl,su,sv⟩
    exact ⟨(across_mem ..).mpr su,(across_mem ..).mpr sv⟩

private theorem inner_length (v : Vertex) (i : Nat) (es : List Side) :
    (innerWalk v i es).length = 2 * es.length := by
  induction es generalizing i with
  | nil => rfl
  | cons e es ih => simp [innerWalk, ih]; omega

theorem boundary_length (v : Vertex) (c : Corner Side) :
    (boundary v c).length = 2*c.sides.length + (if c.marked then 2 else 0) := by
  cases c with
  | mk first rest marked =>
    cases marked <;> simp [boundary,Corner.sides,inner_length] <;> omega

/-- The three possible corner types in a binary dissection. -/
def allowed (s : Star) : Prop :=
  (s.2.length = 2 ∧ s.1 = 1) ∨
  (s.2.length = 3 ∧ s.1 = 1) ∨ (s.2.length = 3 ∧ s.1 = 2)

private theorem cap_allowed (p : Ports) (bits : Nat) :
    ∀ s ∈ capStars p bits, allowed s := by
  simp [capStars,pathStars,allowed]

private theorem move_allowed (m : Move) (l r : Ports) (bits : Nat) :
    ∀ s ∈ moveStars m l r bits, allowed s := by
  cases m <;> simp [moveStars,pathStars,allowed]

private theorem prefix_allowed (a : Prefix ws) : ∀ s ∈ a.stars, allowed s := by
  induction a with
  | left p c => exact cap_allowed p c
  | add m prev p c ih =>
    exact List.forall_mem_append.mpr ⟨ih,move_allowed m prev.port p c⟩

theorem assignment_allowed (a : Assignment word) : ∀ s ∈ a.stars, allowed s := by
  have hlast : ∀ s ∈ lastStars a.rails.port a.capRails, allowed s := by simp [lastStars,allowed]
  exact List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨prefix_allowed a.rails,hlast⟩,
    cap_allowed a.capRails.flip a.capBits⟩

def marked (s : Star) : Bool := decide (s.2.length = s.1 + 1)

/-- s=degree supplies the sides around the original corner. This number is
the length of the alternating walk, including subdivisions, by boundary_length. -/
def faceSides (s : Star) := 2*s.2.length + (if marked s then 2 else 0)

theorem degree_from_face (a : Assignment word) (s : Star) (mem : s ∈ a.stars) :
    faceSides s = 2*(s.1+2) ∧ (faceSides s = 6 ∨ faceSides s = 8) := by
  rcases assignment_allowed a s mem with ⟨d,h⟩ | ⟨d,h⟩ | ⟨d,h⟩ <;>
    simp [faceSides,marked,d,h]

/-- The inequality is twice Robert's local level from Definition 2C.2,
expressed in natural numbers without truncated subtraction. -/
def AssignmentFacesFit (a : Assignment word) : Prop :=
  a.Valid ∧ ∀ s ∈ a.stars, faceSides s ≤ 2*(2+outgoing s)

theorem selected_level_iff (a : Assignment word) : AssignmentFacesFit a ↔ a.Fits := by
  rw [← level_fits_iff]
  change (_ ∧ _) ↔ (_ ∧ _)
  apply and_congr_right
  intro _
  constructor
  · intro fit s hs
    have h := fit s hs
    rw [(degree_from_face a s hs).1] at h
    omega
  · intro fit s hs
    rw [(degree_from_face a s hs).1]
    have h := fit s hs
    omega

theorem binary_selected_level_census (n : Nat) (hn : 4 ≤ n) :
    ∃ census : List History, census.Nodup ∧ census.length = n ∧
      (∀ a : Assignment (wordFor n), AssignmentFacesFit a → a.restrict ∈ census) ∧
      (∀ h ∈ census, ∃ a : Assignment (wordFor n), AssignmentFacesFit a ∧ a.restrict = h ∧
        ∀ b : Assignment (wordFor n), AssignmentFacesFit b → b.restrict = h → b = a) := by
  simpa only [selected_level_iff] using binary_orientation_census n hn

end MuThree.BinaryGeometry.Faces
