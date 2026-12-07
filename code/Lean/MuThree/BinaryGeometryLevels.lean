import MuThree.BinaryGeometry

/-! ## Fitting levels and marked corners

For the stars of an actual edge assignment, total outdegree equals total
prescribed outdegree. Thus the nonnegative levels in Definition 2C.2 force
every level to vanish. Marking a corner of degree d when its target is d−1
and inserting two boundary ends there gives the leg count in Section 3G.
-/

namespace MuThree.BinaryGeometry

open BinaryRail BinaryRail.Orientations

def outgoing (s : Star) := (s.2.map Bool.toNat).sum

def totalOut (stars : List Star) := (stars.map outgoing).sum

def totalReq (stars : List Star) := (stars.map Prod.fst).sum

def nonnegative (stars : List Star) : Prop := ∀ s ∈ stars, s.1 ≤ outgoing s

private theorem out_cons (s : Star) (ss : List Star) :
    totalOut (s::ss) = outgoing s + totalOut ss := rfl

private theorem req_cons (s : Star) (ss : List Star) :
    totalReq (s::ss) = s.1 + totalReq ss := rfl

private theorem total_ge (stars : List Star) (h : nonnegative stars) :
    totalReq stars ≤ totalOut stars := by
  induction stars with
  | nil => exact Nat.le_refl 0
  | cons s ss ih =>
    apply Nat.add_le_add (h s (by simp))
    exact ih (fun t ht => h t (by simp [ht]))

theorem exact_levels (stars : List Star) (balance : totalOut stars = totalReq stars) :
    nonnegative stars ↔ satisfies stars := by
  constructor
  · intro h
    induction stars with
    | nil => simp [satisfies]
    | cons s ss ih =>
      have hhead := h s (by simp)
      have htail : nonnegative ss := fun t ht => h t (by simp [ht])
      have hsum := total_ge ss htail
      rw [out_cons, req_cons] at balance
      have head : outgoing s = s.1 := by omega
      have tail := ih (by omega) htail
      simpa [satisfies, outgoing] using And.intro head tail
  · exact fun h s hs => Nat.le_of_eq (h s hs).symm

def portOut (p : Ports) := p.top.toNat + p.bottom.toNat

private theorem two_ends (b : Bool) : (!b).toNat + b.toNat = 1 := by cases b <;> decide

private theorem joinedOut (xs ys : List Star) :
    totalOut (xs ++ ys) = totalOut xs + totalOut ys := by
  induction xs with
  | nil => simp [totalOut]
  | cons s ss ih => simp only [List.cons_append, out_cons, ih, Nat.add_assoc]

private theorem joinedReq (xs ys : List Star) :
    totalReq (xs ++ ys) = totalReq xs + totalReq ys := by
  induction xs with
  | nil => simp [totalReq]
  | cons s ss ih => simp only [List.cons_append, req_cons, ih, Nat.add_assoc]

private theorem capBalance (p : Ports) (c : Nat) :
    totalOut (capStars p c) + 1 = totalReq (capStars p c) + portOut p := by
  have h0 := two_ends (c.testBit 0)
  have h1 := two_ends (c.testBit 1)
  have h2 := two_ends (c.testBit 2)
  have h3 := two_ends (c.testBit 3)
  have h4 := two_ends (c.testBit 4)
  have h5 := two_ends (c.testBit 5)
  simp only [totalOut, totalReq, outgoing, capStars, pathStars, portOut, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  omega

private theorem moveBalance (m : Move) (l r : Ports) (c : Nat)
    (wire : m = .A → l.bottom = r.bottom) :
    totalOut (moveStars m l r c) + portOut l =
      totalReq (moveStars m l r c) + portOut r := by
  have ht := two_ends l.top
  have hb := two_ends l.bottom
  have h0 := two_ends (c.testBit 0)
  have h1 := two_ends (c.testBit 1)
  have h2 := two_ends (c.testBit 2)
  have h3 := two_ends (c.testBit 3)
  have h4 := two_ends (c.testBit 4)
  have h5 := two_ends (c.testBit 5)
  cases m
  · have same := wire rfl
    simp only [totalOut, totalReq, outgoing, moveStars, pathStars, portOut, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, ← same]
    omega
  · simp only [totalOut, totalReq, outgoing, moveStars, portOut, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega

def Prefix.stars : Prefix ws → List Star
  | .left p c => capStars p c
  | .add m prev p c => prev.stars ++ moveStars m prev.port p c

/-- These constraints make the bit fields honest edge assignments; they
place no outdegree restriction on vertices. -/
def Prefix.Valid : Prefix ws → Prop
  | .left _ c => c < 64
  | .add m prev p c =>
    prev.Valid ∧ c < (match m with | .A => 64 | .D => 8) ∧ (m = .A → prev.port.bottom = p.bottom)

private theorem prefixBalance (a : Prefix ws) (wire : a.Valid) :
    totalOut a.stars + 1 = totalReq a.stars + portOut a.port := by
  induction a with
  | left p c => exact capBalance p c
  | add m prev p c ih =>
    have old := ih wire.1
    have next := moveBalance m prev.port p c wire.2.2
    simp only [Prefix.stars, joinedOut, joinedReq]
    change _ = _ + portOut p
    omega

private theorem satisfies_append (xs ys : List Star) :
    satisfies (xs ++ ys) ↔ satisfies xs ∧ satisfies ys := by
  unfold satisfies
  exact List.forall_mem_append

private theorem prefixFit (a : Prefix ws) :
    a.Fits ↔ a.Valid ∧ satisfies a.stars := by
  induction a with
  | left p c => rfl
  | add m prev p c ih =>
    change prev.Fits ∧ moveFits m prev.port p c ↔ _
    rw [ih]
    simp only [moveFits, Prefix.Valid, Prefix.stars, satisfies_append]
    grind

def lastStars (p q : Ports) : List Star :=
  [(1,[!p.top,q.top]),(1,[!p.bottom,q.bottom])]

def Assignment.stars (a : Assignment word) :=
  a.rails.stars ++ lastStars a.rails.port a.capRails ++ capStars a.capRails.flip a.capBits

def Assignment.Valid (a : Assignment word) := a.rails.Valid ∧ a.capBits < 64

theorem total_level_zero (a : Assignment word) (h : a.Valid) :
    totalOut a.stars = totalReq a.stars := by
  have prev := prefixBalance a.rails h.1
  have cap := capBalance a.capRails.flip a.capBits
  have h0 := two_ends a.rails.port.top
  have h1 := two_ends a.rails.port.bottom
  have h2 := two_ends a.capRails.top
  have h3 := two_ends a.capRails.bottom
  simp only [Assignment.stars, joinedOut, joinedReq]
  have hlast : totalOut (lastStars a.rails.port a.capRails) =
      (!a.rails.port.top).toNat + a.capRails.top.toNat +
        ((!a.rails.port.bottom).toNat + a.capRails.bottom.toNat) := by
    simp [lastStars, totalOut, outgoing]
  have rlast : totalReq (lastStars a.rails.port a.capRails) = 2 := rfl
  simp only [portOut] at prev cap
  change totalOut _ + 1 = totalReq _ + ((!a.capRails.top).toNat + (!a.capRails.bottom).toNat) at cap
  omega

def Assignment.FittingLevels (a : Assignment word) := a.Valid ∧ nonnegative a.stars

theorem level_fits_iff (a : Assignment word) : a.FittingLevels ↔ a.Fits := by
  unfold Assignment.FittingLevels Assignment.Fits
  rw [prefixFit]
  constructor
  · rintro ⟨valid, levels⟩
    have ok := (exact_levels _ (total_level_zero a valid)).mp levels
    rw [Assignment.stars, satisfies_append, satisfies_append] at ok
    exact ⟨⟨valid.1,ok.1.1⟩,ok.1.2,valid.2,ok.2⟩
  · rintro ⟨⟨v1, s1⟩,s2,v2,s3⟩
    have valid : a.Valid := ⟨v1,v2⟩
    refine ⟨valid, (exact_levels _ (total_level_zero a valid)).mpr ?_⟩
    rw [Assignment.stars,satisfies_append,satisfies_append]
    exact ⟨⟨s1,s2⟩,s3⟩

/-- The two boundary ends attached at each marked corner are distinguished. -/
inductive BoundaryEnd where
  | first | second
  deriving DecidableEq, Repr

def endsAt (s : Star) : List BoundaryEnd :=
  if s.2.length = s.1 + 1 then [.first, .second] else []

def numLegs (stars : List Star) := (stars.flatMap endsAt).length

private theorem numLegs_append (xs ys : List Star) :
    numLegs (xs ++ ys) = numLegs xs + numLegs ys := by
  simp [numLegs]

private theorem prefixLegs (a : Prefix ws) :
    numLegs a.stars = 10 + 10 * ws.count .A + 6 * ws.count .D := by
  induction a with
  | left p c => rfl
  | add m prev p c ih =>
    rw [Prefix.stars, numLegs_append, ih]
    cases m <;> simp [numLegs, endsAt, moveStars, pathStars] <;> omega

theorem leg_count (a : Assignment word) :
    numLegs a.stars = 24 + 10 * word.count .A + 6 * word.count .D := by
  rw [Assignment.stars, numLegs_append, numLegs_append, prefixLegs]
  simp [lastStars, capStars, pathStars, numLegs, endsAt]
  omega

theorem binary_leg_bound (n : Nat) (hn : 4 ≤ n) (a : Assignment (wordFor n)) :
    numLegs a.stars ≤ 16 * ((n-2).log2 + 1) - 2 := by
  rw [leg_count]
  exact leg_budget n hn

end MuThree.BinaryGeometry
