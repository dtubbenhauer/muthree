import BinaryRail

/-! ## Edge orientations of the capped binary dissection

Sections 3B and 3G and Appendix CD of the submission assign each polygon
vertex to a cap, a hexagon insertion, or a bottom-marked rung. Here a raw
assignment records independently the directions of the two edges at every
cut, both arrows at the bivalent vertices of the last base cell, and one
bit for each edge internal to each piece. The fitting predicate tests the
signed incidence list at each vertex. The correspondence below identifies
these assignments with the transfer histories; there is no transfer matrix
in the definition of a fitting assignment.
-/

namespace MuThree.BinaryGeometry

open BinaryRail BinaryRail.Orientations

structure Ports where
  top : Bool
  bottom : Bool
  deriving DecidableEq

def opposite (top : Bool) : Ports := ⟨top, !top⟩

def Ports.flip (p : Ports) : Ports := ⟨!p.top, !p.bottom⟩

private theorem ports_eq (p : Ports) (h : p.bottom = !p.top) : opposite p.top = p := by
  cases p
  simp_all [opposite]

/-- An incidence has value true exactly when the arrow leaves the vertex.
The two sides of each edge therefore have complementary incidences. -/
abbrev Star := Nat × List Bool

def satisfies (stars : List Star) : Prop :=
  ∀ v ∈ stars, (v.2.map Bool.toNat).sum = v.1

instance (stars : List Star) : Decidable (satisfies stars) :=
  inferInstanceAs (Decidable (∀ v ∈ stars, (v.2.map Bool.toNat).sum = v.1))

/-- Bits 1,...,5 are in path order from the first endpoint to the second
endpoint of the five-edge path. Each of its four internal vertices is a
hexagonal selected face of prescribed outdegree one. -/
def pathStars (bits : Nat) : List Star :=
  [ (1, [!bits.testBit 1, bits.testBit 2]),
    (1, [!bits.testBit 2, bits.testBit 3]),
    (1, [!bits.testBit 3, bits.testBit 4]),
    (1, [!bits.testBit 4, bits.testBit 5]) ]

/-- The two ends of a bottom-marked cap, followed by the path vertices.
Here p records whether each port points out from its cap vertex. -/
def capStars (p : Ports) (bits : Nat) : List Star :=
  (1, [p.top, bits.testBit 0, bits.testBit 1]) ::
  (2, [p.bottom, !bits.testBit 0, !bits.testBit 5]) :: pathStars bits

/-- X and Y and the outer path of the A-piece; for D, the two bivalent
vertices on the rails followed by the top and bottom rung vertices. -/
def moveStars (m : Move) (l r : Ports) (bits : Nat) : List Star :=
  match m with
  | .A =>
    (2, [!l.top, bits.testBit 0, bits.testBit 1]) ::
    (1, [r.top, !bits.testBit 0, !bits.testBit 5]) :: pathStars bits
  | .D =>
    [(1, [!l.top, bits.testBit 0]), (1, [!l.bottom, bits.testBit 1]),
     (1, [!bits.testBit 0, r.top, bits.testBit 2]),
     (2, [!bits.testBit 1, r.bottom, !bits.testBit 2])]

/-- The lower rail is one uninterrupted edge through an A-piece. -/
def moveFits (m : Move) (l r : Ports) (bits : Nat) : Prop :=
  bits < (match m with | .A => 64 | .D => 8) ∧
  (m = .A → l.bottom = r.bottom) ∧ satisfies (moveStars m l r bits)

def capFits (p : Ports) (bits : Nat) : Prop :=
  bits < 64 ∧ satisfies (capStars p bits)

private theorem coneCap (p : Ports) (c : Nat) :
    capFits p c ↔ c ∈ cap p.top p.bottom := by
  rw [cap, mem_edgeChoices]
  simp [capFits, satisfies, capStars, pathStars, fitsCap, outerFits, bivalent,
    Bool.and_eq_true, List.sum_cons]
  omega

private theorem coneMove (m : Move) (l r : Ports) (c : Nat) :
    moveFits m l r c ↔ c ∈ rawPiece m l.top l.bottom r.top r.bottom := by
  cases m <;> simp only [moveFits, satisfies, moveStars, pathStars, rawPiece, mem_edgeChoices,
    fitsA, fitsD, outerFits, bivalent, Bool.and_eq_true, List.forall_mem_cons, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_assoc,
    List.mem_nil_iff, forall_const, beq_iff_eq] <;> grind

private theorem left_opposite (p : Ports) (c : Nat) (ok : capFits p c) :
    p.bottom = !p.top := by
  obtain ⟨t,b⟩ := p
  have hm := (coneCap ⟨t,b⟩ c).mp ok
  cases t <;> cases b <;> simp_all [cap_requires_opposite]

private theorem next_opposite (m : Move) (l r : Ports) (c : Nat)
    (prior : l.bottom = !l.top) (ok : moveFits m l r c) : r.bottom = !r.top := by
  have hm := (coneMove m l r c).mp ok
  rw [prior] at hm
  obtain ⟨t,b⟩ := r
  cases t <;> cases b <;> simp_all [pieces_preserve_opposite]

/-- The index lists the moves with the most recently attached move first.
Each cut port belongs to both neighboring pieces, and its value is stored
once. The code attached to a move gives only its internal edges. -/
inductive Prefix : List Move → Type where
  | left (p : Ports) (bits : Nat) : Prefix []
  | add {ws : List Move} (m : Move) (prev : Prefix ws) (p : Ports) (bits : Nat) :
      Prefix (m :: ws)

def Prefix.port : Prefix ws → Ports
  | .left p _ | .add _ _ p _ => p

def Prefix.Fits : Prefix ws → Prop
  | .left p bits => capFits p bits
  | .add m prev p bits => prev.Fits ∧ moveFits m prev.port p bits

def Prefix.restrict : Prefix ws → History
  | .left p bits => [(p.top, bits)]
  | .add _ prev _ bits => (prev.port.top, bits) :: prev.restrict

theorem Prefix.port_opposite (a : Prefix ws) (fit : a.Fits) :
    a.port.bottom = !a.port.top := by
  induction a with
  | left p c => exact left_opposite p c fit
  | add m prev p c ih => exact next_opposite m prev.port p c (ih fit.1) fit.2

private def prefixRows : List Move → Family
  | [] => leftEnd
  | m::ws => extend (prefixRows ws) m

private theorem prefixRows_eq (ws : List Move) :
    prefixRows ws = ws.reverse.foldl extend leftEnd := by
  induction ws with
  | nil => rfl
  | cons m ws ih => simp [prefixRows, ih, List.foldl_append]

private theorem nil_not_mem_glue (prior : Family) (choices : Bool → List Nat) :
    [] ∉ glue prior choices := by
  simp [glue, attach, List.mem_flatMap]

theorem Prefix.restrict_mem (a : Prefix ws) (fit : a.Fits) :
    a.restrict ∈ prefixRows ws a.port.top := by
  induction a with
  | left p c =>
    apply List.mem_map.mpr
    refine ⟨c, ?_, rfl⟩
    change c ∈ cap p.top (!p.top)
    simpa [← left_opposite p c fit] using (coneCap p c).mp fit
  | add m prev p c ih =>
    change (prev.port.top, c) :: prev.restrict ∈ glue _ (fun l => piece m l p.top)
    apply (mem_glue ..).mpr
    refine ⟨ih fit.1, ?_⟩
    have hm := (coneMove m prev.port p c).mp fit.2
    rw [prev.port_opposite fit.1, next_opposite m _ _ _ (prev.port_opposite fit.1) fit.2] at hm
    exact hm

/-- Reconstruction restores the lower rail from the upper rail after the
incidence calculation has forced the lower direction. Invalid histories
may have no reconstruction. -/
def restorePrefix : (ws : List Move) → Bool → History → Option (Prefix ws)
  | [], r, [(_, c)] => some (.left (opposite r) c)
  | m :: ws, r, (s,c)::h =>
    (restorePrefix ws s h).map fun prev => .add m prev (opposite r) c
  | _, _, _ => none

theorem Prefix.restore_restrict (a : Prefix ws) (fit : a.Fits) :
    restorePrefix ws a.port.top a.restrict = some a := by
  induction a with
  | left p c => simp [Prefix.port, Prefix.restrict, restorePrefix, ports_eq p (left_opposite p c fit)]
  | add m prev p c ih =>
    change ((restorePrefix _ prev.port.top prev.restrict).map _) = some _
    rw [ih fit.1]
    simp
    exact ports_eq p (next_opposite m _ _ _ (prev.port_opposite fit.1) fit.2)

theorem restorePrefix_mem (ws : List Move) (r : Bool) (h : History)
    (mem : h ∈ prefixRows ws r) :
    ∃ a : Prefix ws, a.Fits ∧ a.port = opposite r ∧ a.restrict = h := by
  induction ws generalizing r h with
  | nil =>
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
    exact ⟨.left (opposite r) c, (coneCap _ _).mpr hc, rfl, rfl⟩
  | cons m ws ih =>
    change h ∈ glue (prefixRows ws) (fun l => piece m l r) at mem
    cases h with
    | nil => exact (nil_not_mem_glue _ _ mem).elim
    | cons hd tail =>
      obtain ⟨s,c⟩ := hd
      obtain ⟨ht,hc⟩ := (mem_glue ..).mp mem
      obtain ⟨prev,hp,hports,hres⟩ := ih s tail ht
      refine ⟨.add m prev (opposite r) c, ⟨hp, ?_⟩, rfl, ?_⟩
      · rw [hports]
        exact (coneMove _ _ _ _).mpr hc
      · simp [Prefix.restrict,hports,opposite,hres]

/-- A complete assignment includes the directions on both internal rail
edges of the right cap. Their two bivalent vertices precede the cap proper
(Appendix CD). 'word' is in the left-to-right order of the paper. -/
structure Assignment (word : List Move) where
  rails : Prefix word.reverse
  capRails : Ports
  capBits : Nat

def Assignment.Fits (a : Assignment word) : Prop :=
  a.rails.Fits ∧
  satisfies [(1, [!a.rails.port.top, a.capRails.top]),
             (1, [!a.rails.port.bottom, a.capRails.bottom])] ∧
  capFits a.capRails.flip a.capBits

private theorem lastRails (p q : Ports) :
    satisfies [(1, [!p.top, q.top]), (1, [!p.bottom, q.bottom])] ↔ p = q := by
  obtain ⟨pt,pb⟩ := p
  obtain ⟨qt,qb⟩ := q
  cases pt <;> cases pb <;> cases qt <;> cases qb <;> decide

def Assignment.restrict (a : Assignment word) : History :=
  (a.rails.port.top, a.capBits) :: a.rails.restrict

def restore (word : List Move) : History → Option (Assignment word)
  | (s,c)::h => (restorePrefix word.reverse s h).map fun prev => ⟨prev, opposite s, c⟩
  | [] => none

theorem Assignment.restore_restrict (a : Assignment word) (fit : a.Fits) :
    restore word a.restrict = some a := by
  obtain ⟨prev,q,c⟩ := a
  obtain ⟨hp,hq,_⟩ := fit
  have eqRails : prev.port = q := (lastRails _ _).mp hq
  subst q
  simp [Assignment.restrict, restore, prev.restore_restrict hp,
    ports_eq _ (prev.port_opposite hp)]

theorem Assignment.restrict_mem (a : Assignment word) (fit : a.Fits) :
    a.restrict ∈ closed word := by
  obtain ⟨prev,q,c⟩ := a
  obtain ⟨hp,hq,hc⟩ := fit
  have eqRails : prev.port = q := (lastRails _ _).mp hq
  subst q
  apply (mem_glue ..).mpr
  constructor
  · simpa [prefixRows_eq] using prev.restrict_mem hp
  · have hm := (coneCap _ _).mp hc
    simpa [Ports.flip, prev.port_opposite hp] using hm

theorem closed_reconstruct (word : List Move) (h : History) (mem : h ∈ closed word) :
    ∃ a : Assignment word, a.Fits ∧ a.restrict = h := by
  cases h with
  | nil => exact (nil_not_mem_glue _ _ mem).elim
  | cons hd tail =>
    obtain ⟨s,c⟩ := hd
    obtain ⟨ht,hc⟩ := (mem_glue ..).mp mem
    have hrow : tail ∈ prefixRows word.reverse s := by simpa [prefixRows_eq] using ht
    obtain ⟨prev,hp,heq,hr⟩ := restorePrefix_mem _ _ _ hrow
    refine ⟨⟨prev,opposite s,c⟩, ⟨hp, (lastRails _ _).mpr heq, ?_⟩, ?_⟩
    · apply (coneCap _ _).mpr
      simpa [opposite, Ports.flip] using hc
    · simp [Assignment.restrict, heq, opposite, hr]

/-- Restriction enumerates every fitting global assignment exactly once.
The last conjunct states uniqueness of the full assignment, including both
seam bits and the right-cap subdivisions. -/
theorem fitting_iff_unique_reconstruction (word : List Move) (h : History) :
    h ∈ closed word ↔ ∃ a : Assignment word, a.Fits ∧ a.restrict = h ∧
      ∀ b : Assignment word, b.Fits → b.restrict = h → b = a := by
  constructor
  · intro mem
    obtain ⟨a,ha,rfl⟩ := closed_reconstruct word h mem
    refine ⟨a,ha,rfl,?_⟩
    intro b hb same
    have eqFull := congrArg (restore word) same
    simpa [b.restore_restrict hb, a.restore_restrict ha] using eqFull
  · rintro ⟨a,ha,rfl,_⟩
    exact a.restrict_mem ha

/-- Finite, duplicate-free census with an explicit restriction/reconstruction
criterion for the raw global edge assignments and no geometric hypothesis. -/
theorem binary_orientation_census (n : Nat) (hn : 4 ≤ n) :
    ∃ census : List History, census.Nodup ∧ census.length = n ∧
      (∀ a : Assignment (wordFor n), a.Fits → a.restrict ∈ census) ∧
      (∀ h ∈ census, ∃ a : Assignment (wordFor n), a.Fits ∧ a.restrict = h ∧
        ∀ b : Assignment (wordFor n), b.Fits → b.restrict = h → b = a) := by
  exact ⟨closed _, closed_nodup _, closed_returns_input n hn,
    fun a fit => a.restrict_mem fit, fun h mem => (fitting_iff_unique_reconstruction _ h).mp mem⟩

end MuThree.BinaryGeometry
