import Std

/-! Sections 5A–B. The seven-hexagon disk consists of the six edges of the
central hexagon, six spokes and six three-edge outer paths. The two exterior
legs in one petal have the color of that petal. Around the central face
these colors alternate 1, 2. Color 0 is the central face color. -/
namespace MuThree.Honeycomb

abbrev Color := Fin 3
def distinct3 (x y z : Color) : Bool := x != y && x != z && y != z
def missing (x y : Color) : Color := if x != 0 && y != 0 then 0 else if x != 1 && y != 1 then 1 else 2

/-- A full petal stores its central edge, the spoke at its initial corner,
and the three successive edges forming its outer path. -/
structure Petal where
  inner : Color
  spoke : Color
  first : Color
  middle : Color
  last : Color
  deriving DecidableEq, Repr

structure Side where
  inner : Color
  outer : Color
  deriving DecidableEq, Repr

def reduce (p : Petal) : Side := ⟨p.inner,p.first⟩

def fits (prev cur : Petal) (leg : Color) : Bool :=
  distinct3 prev.inner cur.inner cur.spoke && distinct3 prev.last cur.first cur.spoke &&
  distinct3 cur.first cur.middle leg && distinct3 cur.middle cur.last leg

def allowed (prev cur : Side) (leg : Color) : Bool :=
  prev.inner != cur.inner && prev.outer != cur.outer && cur.outer != leg &&
  missing prev.inner cur.inner == missing prev.outer cur.outer

def restore (prev cur : Side) (leg : Color) : Petal :=
  ⟨cur.inner, missing prev.inner cur.inner, cur.outer, missing cur.outer leg, cur.outer⟩

private theorem forced : ∀ x y z : Color, distinct3 x y z = true →
    x ≠ y ∧ x ≠ z ∧ z = missing x y ∧ y = missing x z := by decide
private theorem distinct_missing : ∀ x y : Color, x ≠ y → distinct3 x y (missing x y) = true := by decide
private theorem outer_vertex : ∀ x l : Color, x ≠ l →
    distinct3 x (missing x l) l = true ∧ distinct3 (missing x l) x l = true := by decide

theorem outer_continues {a b : Petal} {l : Color} (h : fits a b l = true) :
    b.first = b.last := by
  have pair : ∀ x y z l : Color, distinct3 x y l && distinct3 y z l → x = z := by decide
  simp [fits] at h
  exact pair b.first b.middle b.last l (by simp [h.1.2,h.2])

theorem restrict_fits (a b : Petal) (l : Color) (ha : a.first = a.last)
    (h : fits a b l = true) : allowed (reduce a) (reduce b) l = true ∧
    restore (reduce a) (reduce b) l = b := by
  have hb := outer_continues h
  simp [fits] at h
  obtain ⟨⟨⟨inner, outer⟩, mid⟩, _⟩ := h
  have fi := forced _ _ _ inner
  have fo := forced _ _ _ outer
  have fm := forced _ _ _ mid
  constructor
  · simp [allowed,reduce,ha,fi.1,fo.1,fm.2.1,←fi.2.2.1,←fo.2.2.1]
  · obtain ⟨innerB,spokeB,firstB,middleB,lastB⟩ := b
    change Petal.mk innerB (missing a.inner innerB) firstB (missing firstB l) firstB = _
    have eqS : spokeB = missing a.inner innerB := fi.2.2.1
    have eqM : middleB = missing firstB l := fm.2.2.2
    change firstB = lastB at hb
    rw [←eqS,←eqM,hb]

theorem fits_restore (a b c : Side) (l₀ l : Color) (h : allowed b c l = true) :
    fits (restore a b l₀) (restore b c l) l = true := by
  simp [allowed] at h
  obtain ⟨⟨⟨hi,ho⟩,hl⟩,hm⟩ := h
  obtain ⟨u,v⟩ := outer_vertex _ _ hl
  simp only [fits,restore]
  rw [distinct_missing _ _ hi,hm,distinct_missing _ _ ho,u,v]
  rfl

def sides : List Side := ([0,1,2] : List Color).flatMap fun x =>
  ([0,1,2] : List Color).map fun y => ⟨x,y⟩

def extensions (first prev : Side) (firstLeg : Color) : List Color → List (List Side)
  | [] => if allowed prev first firstLeg then [[]] else []
  | leg :: rest => sides.flatMap fun cur =>
    if allowed prev cur leg then (extensions first cur firstLeg rest).map (cur :: ·) else []

def flower : List (List Side) :=
  sides.flatMap fun first => (extensions first first 1 [2,1,2,1,2]).map (first :: ·)

def admissible (first prev : Side) (firstLeg : Color) : List Color → List Side → Prop
  | [], [] => allowed prev first firstLeg = true
  | l :: ls, s :: ss => allowed prev s l = true ∧ admissible first s firstLeg ls ss
  | _, _ => False

private theorem all_sides (s : Side) : s ∈ sides := by
  obtain ⟨x,y⟩ := s
  have all : ∀ z : Color, z ∈ ([0,1,2] : List Color) := by decide
  exact List.mem_flatMap.mpr ⟨x, all x, List.mem_map.mpr ⟨y, all y, rfl⟩⟩

theorem extensions_complete (f p : Side) (l : Color) (ls : List Color) (w : List Side) :
    w ∈ extensions f p l ls ↔ admissible f p l ls w := by
  induction ls generalizing p w with
  | nil =>
    cases w <;> cases h : allowed p f l <;> simp [extensions,admissible,h]
  | cons a as ih =>
    cases w with
    | nil =>
      simp [extensions,admissible,List.mem_flatMap]
    | cons b bs =>
      constructor
      · intro h
        obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp h
        split at hj <;> rename_i hj'
        · obtain ⟨v,hv,eq⟩ := List.mem_map.mp hj
          cases eq
          exact ⟨hj',(ih _ _).mp hv⟩
        · contradiction
      · intro h
        obtain ⟨ok,tail⟩ := h
        apply List.mem_flatMap.mpr
        refine ⟨b,all_sides b,?_⟩
        simp only [ok,if_true]
        exact List.mem_map.mpr ⟨bs,(ih _ _).mpr tail,rfl⟩

theorem flower_complete (s : Side) (w : List Side) :
    s :: w ∈ flower ↔ admissible s s 1 [2,1,2,1,2] w := by
  constructor
  · intro h
    obtain ⟨j,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp h
    cases eq
    exact (extensions_complete ..).mp hv
  · intro h
    exact List.mem_flatMap.mpr ⟨s,all_sides s,
      List.mem_map.mpr ⟨w,(extensions_complete ..).mpr h,rfl⟩⟩

set_option maxRecDepth 12000 in
theorem periodic_flower_count : flower.length = 21 ∧ flower.Nodup := by decide

/-- Signed inclusion–exclusion on the coloring fiber. A disk which was
already retracted contributes rank one. For each remaining disk subtract
the rank obtained by retracting it. -/
def mixedRank : List Int → Int
  | [] => 1
  | d :: ds => d * mixedRank ds - mixedRank ds

theorem mixedRank_product (dims : List Int) :
    mixedRank dims = (dims.map (· - 1)).foldr (· * ·) 1 := by
  induction dims with
  | nil => rfl
  | cons d ds ih => simp [mixedRank, ih, Int.sub_mul]

theorem periodic_sector_rank (k : Nat) : mixedRank (List.replicate k 21) = 20^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,mixedRank,ih,Int.pow_succ]
    omega

end MuThree.Honeycomb
