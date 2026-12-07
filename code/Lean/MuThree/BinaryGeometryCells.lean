import MuThree.BinaryGeometryDisk
import BinaryRail

/-! ## Polygon cells of a binary word

Between adjacent rungs a run of h copies of A produces one (2h+6)-gon.
Number its sides from 0 at the left rung. The ear chords are at 2,4,...,2h,
the right rung is side 2h+3, and the two ordinary lower edges follow it.
Each ear and each of the two caps is an ordinary hexagon. The following
sewing tables identify the two sides at every chord and leave every other
side exposed on the rim.
-/

namespace MuThree.BinaryGeometry.Cells
open BinaryRail MuThree.BinaryGeometry.Disk MuThree.BinaryGeometry.Web

/-- The list of successive runs of A. There is one more gap than D letters. -/
def runs : List Move → Nat × List Nat
  | [] => (0,[])
  | .A::w => let (h,hs) := runs w; (h+1,hs)
  | .D::w => let (h,hs) := runs w; (0,h::hs)

def heights (word : List Move) := (runs word).1 :: (runs word).2

theorem run_counts (word : List Move) :
    (heights word).length = word.count .D + 1 ∧ (heights word).sum = word.count .A := by
  induction word with
  | nil => decide
  | cons m w ih =>
    cases m <;> cases eq : runs w with
    | mk h hs => simp [heights,runs,eq] at * <;> omega

inductive Face where
  | left | right | base (j : Nat) | ear (j k : Nat)
  deriving DecidableEq, Repr

inductive Join where
  | rung (j : Nat) | ear (j k : Nat)
  deriving DecidableEq, Repr

structure Layout where
  gaps : Nat
  nonempty : 0<gaps
  height : Nat → Nat

def ofWord (word : List Move) : Layout :=
  ⟨(heights word).length, by simp [heights],fun j => ((heights word)[j]?).getD 0⟩

def Layout.validFace (p : Layout) : Face → Prop
  | .left | .right => True
  | .base j => j < p.gaps
  | .ear j k => j < p.gaps ∧ k < p.height j

def Layout.validJoin (p : Layout) : Join → Prop
  | .rung j => j ≤ p.gaps
  | .ear j k => j < p.gaps ∧ k < p.height j

def Layout.size (p : Layout) : Face → Nat
  | .base j => 2*p.height j+6
  | _ => 6

abbrev Side (p : Layout) := {s : Face × Nat // p.validFace s.1 ∧ s.2 < p.size s.1}

/-- The bit specifies one of two incidences of a shared side. At a rung
false is the polygon to its left and true the polygon to its right. At
an ear false is the base polygon and true the added hexagon. -/
def owner (p : Layout) : Face → Nat → Option (Join × Bool)
  | .left,i => if i=0 then some (.rung 0,false) else none
  | .right,i => if i=0 then some (.rung p.gaps,true) else none
  | .ear j k,i => if i=0 then some (.ear j k,true) else none
  | .base j,i =>
    if i=0 then some (.rung j,true)
    else if i=2*p.height j+3 then some (.rung (j+1),false)
    else if i%2=0 ∧ i≤2*p.height j then some (.ear j (i/2-1),false)
    else none

def locate (p : Layout) : Join → Bool → Face × Nat
  | .rung j,false =>
    if j=0 then (.left,0) else (.base (j-1), 2*p.height (j-1)+3)
  | .rung j,true => if j=p.gaps then (.right,0) else (.base j,0)
  | .ear j k,false => (.base j, 2*k+2)
  | .ear j k,true => (.ear j k,0)

theorem locate_valid (p : Layout) (j : Join) (h : p.validJoin j) (b : Bool) :
    let v := locate p j b
    p.validFace v.1 ∧ v.2 < p.size v.1 := by
  cases j with
  | rung j =>
    change j≤p.gaps at h
    cases b <;> simp [locate] <;> split <;> simp_all [Layout.validFace,Layout.size] <;> omega
  | ear j k =>
    obtain ⟨hj,hk⟩ := h
    cases b <;> simp [locate,Layout.validFace,Layout.size,hj,hk] <;> omega

theorem owner_locate (p : Layout) (j : Join) (h : p.validJoin j) (b : Bool) :
    owner p (locate p j b).1 (locate p j b).2 = some (j,b) := by
  have positive := p.nonempty
  cases j with
  | rung j =>
    change j≤p.gaps at h
    cases b <;> simp only [locate] <;> split <;> simp_all [owner] <;> omega
  | ear j k =>
    obtain ⟨hj,hk⟩ := h
    cases b <;> simp [locate,owner] <;> grind

theorem owner_spec (p : Layout) (s : Side p) (j : Join) (b : Bool)
    (code : owner p s.val.1 s.val.2 = some (j,b)) :
    p.validJoin j ∧ locate p j b=s.val := by
  obtain ⟨⟨f,i⟩,hf,hi⟩ := s
  cases f with
  | left => simp [owner] at code; grind [locate,Layout.validJoin]
  | right => simp [owner] at code; grind [locate,Layout.validJoin]
  | ear g k =>
    change g<p.gaps ∧ k<p.height g at hf
    simp [owner] at code
    grind [locate,Layout.validJoin]
  | base g =>
    change g<p.gaps at hf
    simp only [owner] at code
    split at code
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj code)
      simp_all [locate,Layout.validJoin,Nat.ne_of_lt]
      omega
    · split at code
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj code)
        simp_all [locate,Layout.validJoin]
        omega
      · split at code
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj code)
          simp [locate,Layout.validJoin,hf]
          omega
        · contradiction

def mate (p : Layout) (s : Side p) : Side p :=
  match h : owner p s.val.1 s.val.2 with
  | none => s
  | some (j,b) => ⟨locate p j (!b),locate_valid _ _ (owner_spec _ _ _ _ h).1 _⟩

def isGlued (p : Layout) (s : Side p) := (owner p s.val.1 s.val.2).isSome

private theorem mate_locate (p : Layout) (j : Join) (hj : p.validJoin j) (b : Bool) :
    mate p ⟨locate p j b,locate_valid p j hj b⟩ =
      ⟨locate p j (!b),locate_valid p j hj (!b)⟩ := by
  have h := owner_locate p j hj b
  unfold mate
  split <;> simp_all

private theorem assigned (p : Layout) (s : Side p) (j : Join) (b : Bool)
    (h : owner p s.val.1 s.val.2 = some (j,b)) :
    s = ⟨locate p j b,locate_valid p j (owner_spec p s j b h).1 b⟩ :=
  Subtype.ext (owner_spec p s j b h).2.symm

private theorem mate_free (p : Layout) (s : Side p) (eq : owner p s.val.1 s.val.2 = none) :
    mate p s=s := by
  unfold mate
  split <;> simp_all

theorem mate_involution (p : Layout) (s : Side p) : mate p (mate p s)=s := by
  cases eq : owner p s.val.1 s.val.2 with
  | none => simp [mate_free p s eq]
  | some z =>
    obtain ⟨j,b⟩ := z
    have hj := (owner_spec p s j b eq).1
    have hs := assigned p s j b eq
    rw [hs,mate_locate p j hj,mate_locate p j hj]
    cases b <;> rfl

theorem glued_mate (p : Layout) (s : Side p) : isGlued p (mate p s)=isGlued p s := by
  cases eq : owner p s.val.1 s.val.2 with
  | none => simp [mate_free p s eq]
  | some z =>
    obtain ⟨j,b⟩ := z
    have hj := (owner_spec p s j b eq).1
    rw [assigned p s j b eq,mate_locate p j hj]
    simp [isGlued,owner_locate p j hj]

theorem glued_different (p : Layout) (s : Side p) (hg : isGlued p s) : mate p s ≠ s := by
  cases eq : owner p s.val.1 s.val.2 with
  | none => simp [isGlued,eq] at hg
  | some z =>
    obtain ⟨j,b⟩ := z
    have hj := (owner_spec p s j b eq).1
    rw [assigned p s j b eq,mate_locate p j hj]
    intro same
    have code := congrArg (fun t : Side p => owner p t.val.1 t.val.2) same
    simp [owner_locate p j hj] at code

def advance (length i : Nat) := if i+1<length then i+1 else 0
def retreat (length i : Nat) := if 0<i then i-1 else length-1

def next (p : Layout) (s : Side p) : Side p :=
  ⟨(s.val.1,advance (p.size s.val.1) s.val.2),s.property.1,by
    have := s.property.2
    change advance _ s.val.2 < p.size s.val.1
    unfold advance
    split <;> omega⟩

def prev (p : Layout) (s : Side p) : Side p :=
  ⟨(s.val.1,retreat (p.size s.val.1) s.val.2),s.property.1,by
    have := s.property.2
    change retreat _ s.val.2 < p.size s.val.1
    unfold retreat
    split <;> omega⟩

private theorem base_test (p : Layout) (g i : Nat) :
    (owner p (.base g) i).isSome =
      decide (i=0 ∨ i=2*p.height g+3 ∨ (i%2=0 ∧ i≤2*p.height g)) := by
  simp only [owner]
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

private theorem adjacent_free (p : Layout) (s : Side p) (h : isGlued p s) :
    isGlued p (next p s)=false ∧ isGlued p (prev p s)=false := by
  obtain ⟨⟨f,i⟩,hf,hi⟩ := s
  change (owner p f i).isSome at h
  change (owner p f (advance (p.size f) i)).isSome=false ∧
    (owner p f (retreat (p.size f) i)).isSome=false
  cases f with
  | base g =>
    simp only [base_test,decide_eq_true_eq,decide_eq_false_iff_not,Layout.size,advance,retreat] at *
    split <;> split <;> omega
  | left | right | ear _ _ =>
    simp only [owner,Layout.size] at *
    split at h <;> simp_all [advance,retreat]

def binary (p : Layout) : Disk.Cells (Side p) where
  next := next p
  prev := prev p
  mate := mate p
  glued := isGlued p
  next_prev s := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    change advance (p.size s.val.1) (retreat (p.size s.val.1) s.val.2) = s.val.2
    have := s.property.2
    unfold advance retreat
    split <;> split <;> omega
  prev_next s := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    change retreat (p.size s.val.1) (advance (p.size s.val.1) s.val.2) = s.val.2
    have := s.property.2
    unfold retreat advance
    split <;> split <;> omega
  mate_mate := mate_involution p
  glued_mate := glued_mate p
  distinct_mate := glued_different p
  isolated_next s h := (adjacent_free p s h).1
  isolated_prev s h := (adjacent_free p s h).2

private theorem advance_mod (L i : Nat) (hi : i < L) : advance L i = (i+1)%L := by
  unfold advance
  split
  · exact (Nat.mod_eq_of_lt (by omega)).symm
  · have eq : i+1=L := by omega
    simp [eq]

theorem cell_coordinate (p : Layout) (s : Side p) (n : Nat) :
    (iter (binary p).next n s).val =
      (s.val.1,(s.val.2+n) % p.size s.val.1) := by
  induction n with
  | zero => simp [iter,Nat.mod_eq_of_lt s.property.2]
  | succ n ih =>
    change ((iter (binary p).next n s).val.1,
      advance (p.size (iter (binary p).next n s).val.1) (iter (binary p).next n s).val.2) = _
    rw [ih]
    have hp : 0 < p.size s.val.1 := Nat.zero_lt_of_lt s.property.2
    simp [advance_mod _ _ (Nat.mod_lt _ hp),Nat.mod_add_mod,Nat.add_assoc]

theorem face_period (p : Layout) (s : Side p) :
    Period (binary p).next s (p.size s.val.1) := by
  let L := p.size s.val.1
  have iLt := s.property.2
  refine ⟨by omega,?_,?_⟩
  · apply Subtype.ext
    rw [cell_coordinate]
    simp [Nat.add_mod_right,Nat.mod_eq_of_lt iLt]
  · intro k hk hkn eq
    have same := congrArg (fun i : Side p => i.val.2) eq
    change (iter (binary p).next k s).val.2 = s.val.2 at same
    rw [cell_coordinate] at same
    change (s.val.2+k) % L = s.val.2 at same
    by_cases lt : s.val.2+k < L
    · rw [Nat.mod_eq_of_lt lt] at same
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : s.val.2+k ≥ L)] at same
      have reduced : s.val.2+k-L < L := by dsimp [L] at *; omega
      rw [Nat.mod_eq_of_lt reduced] at same
      dsimp [L] at *
      omega

/-- The original cells of the dissection become web faces of length six or
two times the number of ears on a base plus six. This is a first-return
calculation in the web's rotation system, for every word. -/
theorem binary_cell_face (word : List Move) (s : Side (ofWord word)) :
    Period (sewn (binary (ofWord word))).faceStep (.inside s,.forward)
      ((ofWord word).size s.val.1) ∧
    ∃ k, (ofWord word).size s.val.1 = 2*k+6 := by
  refine ⟨(bounded_cell_face _ _ _).mpr (face_period _ _),?_⟩
  cases h : s.val.1 with
  | base j => exact ⟨_,rfl⟩
  | left | right | ear _ _ => exact ⟨0,rfl⟩

end MuThree.BinaryGeometry.Cells
