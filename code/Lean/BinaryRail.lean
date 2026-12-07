import Std

/-!
# Binary transfer rows

This pilot checks the arithmetic in “A hexagon on one rail” in the manuscript.
The first part proves the arithmetic of the two row maps and right cap. The
second derives them from the local edge orientations and proves a gluing rule.
The leg costs and the identification with the integral foam pairing are inputs
from the manuscript.

Run from the workspace root with
`lean +leanprover/lean4:v4.22.0-rc2 Lean/BinaryRail.lean`.
-/

namespace BinaryRail

inductive Move where
  | A | D
  deriving DecidableEq, Repr

open Move

def step (row : Nat × Nat) : Move → Nat × Nat
  | A => (2 * row.1, row.2)
  | D => (row.1 + row.2, row.2)

def rightCap (row : Nat × Nat) : Nat := row.1 + 2 * row.2

/-- For prefixes 10 and 11, start at (2, 1) and optionally add one.
For longer prefixes, encode the higher bits and append A (even) or AD (odd).
Only inputs at least two occur in the construction. -/
def prefixWord (h : Nat) : List Move :=
  if h < 4 then
    if h = 3 then [D] else []
  else
    prefixWord (h / 2) ++ (if h % 2 = 0 then [A] else [A, D])
termination_by h
decreasing_by omega

theorem prefix_invariants (h : Nat) (lower : 2 ≤ h) :
    (prefixWord h).foldl step (2, 1) = (h, 1) ∧
    (prefixWord h).count A + 1 = h.log2 ∧
    (prefixWord h).count D ≤ h.log2 := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    by_cases short : h < 4
    · have cases' : h = 2 ∨ h = 3 := by omega
      rcases cases' with rfl | rfl <;> simp [prefixWord, Nat.log2, step]
    · obtain ⟨row, doubles, additions⟩ := ih (h / 2) (by omega) (by omega)
      have word : prefixWord h =
          prefixWord (h / 2) ++ (if h % 2 = 0 then [A] else [A, D]) := by
        rw [prefixWord, if_neg short]
      have bits : h.log2 = (h / 2).log2 + 1 := by
        rw [Nat.log2, if_pos lower]
      rw [word, List.foldl_append, List.count_append, List.count_append, row, bits]
      by_cases even : h % 2 = 0 <;> simp [even, step] <;> omega

/-- The construction encodes the binary digits of n − 2. -/
def wordFor (n : Nat) : List Move := prefixWord (n - 2)

theorem cap_returns_input (n : Nat) (lower : 4 ≤ n) :
    rightCap ((wordFor n).foldl step (2, 1)) = n := by
  obtain ⟨row, _, _⟩ := prefix_invariants (n - 2) (by omega)
  rw [wordFor, row, rightCap]
  omega

/-- The upper bound counts 24 initial legs and 10 or 6 more for each A or D. -/
theorem leg_budget (n : Nat) (lower : 4 ≤ n) :
    24 + 10 * (wordFor n).count A + 6 * (wordFor n).count D ≤
      16 * ((n - 2).log2 + 1) - 2 := by
  obtain ⟨_, doubles, additions⟩ := prefix_invariants (n - 2) (by omega)
  unfold wordFor
  omega

theorem thirteen :
    wordFor 13 = [A, D, A, D] ∧
    rightCap ((wordFor 13).foldl step (2, 1)) = 13 ∧
    24 + 10 * (wordFor 13).count A + 6 * (wordFor 13).count D = 56 := by
  simp [wordFor, prefixWord, step, rightCap]

#print axioms prefix_invariants
#print axioms cap_returns_input
#print axioms leg_budget
#print axioms thirteen

end BinaryRail

namespace BinaryRail.Orientations

/-! A port bit is true for a rightward horizontal arrow. At a vertex the bit
on an edge arriving from the left must therefore be negated to count outgoing
arrows. Vertical bits point from top to bottom. All five outer bits follow
the boundary path from its first endpoint to its second endpoint. -/

def bivalent (before after : Bool) : Bool :=
  (!before).toNat + after.toNat == 1

theorem bivalent_iff (before after : Bool) :
    bivalent before after = true ↔ before = after := by
  cases before <;> cases after <;> decide

/-- Bit 0 is the direct edge. Bits 1 through 5 follow the five-edge outer
route, with four bivalent vertices between successive edges. -/
def outerFits (code : Nat) : Bool :=
  bivalent (code.testBit 1) (code.testBit 2) &&
  bivalent (code.testBit 2) (code.testBit 3) &&
  bivalent (code.testBit 3) (code.testBit 4) &&
  bivalent (code.testBit 4) (code.testBit 5)

/-- For the A piece, lt/lb are the incoming top/bottom port positions and
rt/rb the outgoing positions. Each bit specifies the arrow direction in the
global coordinate system, regardless of the side of the piece. X and Y
require two and one outgoing arrows respectively. The lower rail is unbroken. -/
def fitsA (lt lb rt rb : Bool) (code : Nat) : Bool :=
  (lb == rb) && outerFits code &&
  ((!lt).toNat + (code.testBit 0).toNat + (code.testBit 1).toNat == 2) &&
  (rt.toNat + (!(code.testBit 0)).toNat + (!(code.testBit 5)).toNat == 1)

/-- The D piece has one bivalent vertex on each rail immediately before
the rung. Bits 0 and 1 point right on their respective interior rail edges.
Bit 2 points down the rung. The top requires one outgoing arrow, the bottom two. -/
def fitsD (lt lb rt rb : Bool) (code : Nat) : Bool :=
  let t := code.testBit 0
  let b := code.testBit 1
  let down := code.testBit 2
  bivalent lt t && bivalent lb b &&
  ((!t).toNat + rt.toNat + down.toNat == 1) &&
  ((!b).toNat + rb.toNat + (!down).toNat == 2)

/-- At a contracted bottom-marked cap the direct edge and the outer path
both go between the two rung vertices. The two port arguments say whether
the corresponding edge points OUT of its vertex. Possible rail subdivisions
continue the prescribed direction uniquely by bivalent_iff. -/
def fitsCap (topOut bottomOut : Bool) (code : Nat) : Bool :=
  outerFits code &&
  (topOut.toNat + (code.testBit 0).toNat + (code.testBit 1).toNat == 1) &&
  (bottomOut.toNat + (!(code.testBit 0)).toNat + (!(code.testBit 5)).toNat == 2)

def edgeChoices (bits : Nat) (fits : Nat → Bool) : List Nat :=
  (List.range (2 ^ bits)).filter fits

theorem mem_edgeChoices (bits code : Nat) (fits : Nat → Bool) :
    code ∈ edgeChoices bits fits ↔ code < 2 ^ bits ∧ fits code = true := by
  simp [edgeChoices, List.mem_range]

theorem edgeChoices_nodup (bits : Nat) (fits : Nat → Bool) :
    (edgeChoices bits fits).Nodup :=
  List.filter_sublist.nodup List.nodup_range

def rawPiece : Move → Bool → Bool → Bool → Bool → List Nat
  | .A, lt, lb, rt, rb => edgeChoices 6 (fitsA lt lb rt rb)
  | .D, lt, lb, rt, rb => edgeChoices 3 (fitsD lt lb rt rb)

def cap (topOut bottomOut : Bool) : List Nat := edgeChoices 6 (fitsCap topOut bottomOut)

theorem cap_requires_opposite (t : Bool) : cap t t = [] := by
  cases t <;> decide

theorem pieces_preserve_opposite (m : Move) (l r : Bool) :
    rawPiece m l (!l) r r = [] := by
  cases m <;> cases l <;> cases r <;> decide

def piece (m : Move) (l r : Bool) : List Nat := rawPiece m l (!l) r (!r)

/-- In figure rail-orientations the two leftward panels point along precisely
one of the direct and outer routes (codes 1 and 62). In the rightward panel
both routes point from X to Y (code 63). Crossed port states do not fit. -/
theorem hexagon_panels :
    piece .A false false = [1, 62] ∧ piece .A false true = [] ∧
    piece .A true false = [] ∧ piece .A true true = [63] := by decide

theorem local_counts (m : Move) :
    (((piece m false false).length, (piece m false true).length),
      ((piece m true false).length, (piece m true true).length)) =
      match m with
      | .A => ((2, 0), (0, 1))
      | .D => ((1, 0), (1, 1)) := by
  cases m <;> decide

theorem cap_counts : ((cap false true).length, (cap true false).length) = (2, 1) := by
  decide

/-! A history records the direction of each seam and the internal edge code
of each fragment, newest first. The rightmost port direction is specified
by the index of a boundary family. Matching the top port matches both ports
by cap_requires_opposite and pieces_preserve_opposite. -/

abbrev History := List (Bool × Nat)
abbrev Family := Bool → List History

def attach (seam : Bool) (prior : List History) (choices : List Nat) : List History :=
  prior.flatMap fun h => choices.map fun c => (seam, c) :: h

theorem mem_attach (s t : Bool) (c : Nat) (h : History)
    (prior : List History) (choices : List Nat) :
    (t, c) :: h ∈ attach s prior choices ↔ s = t ∧ h ∈ prior ∧ c ∈ choices := by
  simp [attach, List.mem_flatMap, List.mem_map]
  grind

theorem length_attach (s : Bool) (prior : List History) (choices : List Nat) :
    (attach s prior choices).length = prior.length * choices.length := by
  induction prior with
  | nil => simp [attach]
  | cons h hs ih => simp [attach, Nat.add_mul] at ih ⊢; omega

theorem attach_nodup (s : Bool) {prior : List History} {choices : List Nat}
    (hp : prior.Nodup) (hc : choices.Nodup) : (attach s prior choices).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro p _
    apply List.pairwise_map.mpr
    exact hc.imp fun ne eq => ne (by simpa using eq)
  · apply hp.imp
    intro p q ne a ha b hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    intro eq
    exact ne (List.cons.inj eq).2

def glue (prior : Family) (choices : Bool → List Nat) : List History :=
  attach false (prior false) (choices false) ++ attach true (prior true) (choices true)

theorem mem_glue (prior : Family) (choices : Bool → List Nat) (s : Bool) (c : Nat) (h : History) :
    (s, c) :: h ∈ glue prior choices ↔ h ∈ prior s ∧ c ∈ choices s := by
  cases s <;> simp [glue, mem_attach]

theorem length_glue (prior : Family) (choices : Bool → List Nat) :
    (glue prior choices).length =
      (prior false).length * (choices false).length + (prior true).length * (choices true).length := by
  simp [glue, length_attach]

theorem glue_nodup (prior : Family) (choices : Bool → List Nat)
    (hp : ∀ s, (prior s).Nodup) (hc : ∀ s, (choices s).Nodup) :
    (glue prior choices).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨attach_nodup _ (hp _) (hc _), attach_nodup _ (hp _) (hc _), ?_⟩
  intro a ha b hb
  simp only [attach, List.mem_flatMap, List.mem_map] at ha hb
  obtain ⟨_, _, _, _, rfl⟩ := ha
  obtain ⟨_, _, _, _, rfl⟩ := hb
  simp

def leftEnd (r : Bool) : List History := (cap r (!r)).map fun c => [(r, c)]
def extend (prior : Family) (m : Move) : Family := fun r => glue prior (fun l => piece m l r)
def closed (word : List Move) : List History :=
  glue (word.foldl extend leftEnd) (fun l => cap (!l) l)

theorem closed_nodup (word : List Move) : (closed word).Nodup := by
  have grow (w : List Move) (prior : Family) (hp : ∀ s, (prior s).Nodup) :
      ∀ s, ((w.foldl extend prior) s).Nodup := by
    induction w generalizing prior with
    | nil => exact hp
    | cons m ms ih =>
      apply ih
      intro r
      apply glue_nodup _ _ hp
      intro l
      cases m <;> exact edgeChoices_nodup _ _
  apply glue_nodup
  · apply grow
    intro s
    apply List.pairwise_map.mpr
    exact (edgeChoices_nodup 6 (fitsCap s (!s))).imp fun ne eq => ne (by simpa using eq)
  · intro s
    exact edgeChoices_nodup _ _

def counts (prior : Family) : Nat × Nat := ((prior false).length, (prior true).length)

theorem transfer (m : Move) (prior : Family) :
    counts (extend prior m) = step (counts prior) m := by
  have tables := local_counts m
  cases m <;> simp only [Prod.mk.injEq] at tables <;>
    obtain ⟨⟨ff, ft⟩, tf, tt⟩ := tables <;>
    simp [counts, extend, length_glue, ff, ft, tf, tt, step] <;> omega

theorem transfer_word (word : List Move) (prior : Family) :
    counts (word.foldl extend prior) = word.foldl step (counts prior) := by
  induction word generalizing prior with
  | nil => rfl
  | cons m ms ih => simp [List.foldl_cons, ih, transfer]

theorem closed_returns_input (n : Nat) (lower : 4 ≤ n) : (closed (wordFor n)).length = n := by
  have caps := cap_counts
  simp only [Prod.mk.injEq] at caps
  have left : counts leftEnd = (2, 1) := by simp [counts, leftEnd, caps]
  have finish := cap_returns_input n lower
  rw [← left, ← transfer_word] at finish
  simp [rightCap, counts] at finish
  simp [closed, length_glue, caps, Nat.mul_comm] at *
  omega

end BinaryRail.Orientations
