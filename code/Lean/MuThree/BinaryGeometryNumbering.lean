import MuThree.BinaryGeometryMatching

/-! ## Numbering the actual red edges of the sewn web

The orientations in this file live on the polygon-cell incidences. The same
side is seen in opposite boundary directions in its two incident polygons.
A free upper or lower rail segment, a five-edge cap or ear path, or a shared
rung/chord gives one numbered edge. The two recovery maps below check the
correspondence and every orientation reversal for arbitrary run lengths.
-/

namespace MuThree.BinaryGeometry.Numbering
open MuThree.BinaryGeometry.Cells MuThree.BinaryGeometry.Disk

inductive FreeKey where
  | cap (right : Bool) (k : Nat)
  | ear (j ear segment : Nat)
  | top (j gap : Nat)
  | topEnd (j : Nat)
  | bottom (j : Nat) (right : Bool)
  deriving DecidableEq, Repr

def validFree (p : Layout) : FreeKey → Prop
  | .cap _ k => k<5
  | .ear j a k => j<p.gaps ∧ a<p.height j ∧ k<5
  | .top j k => j<p.gaps ∧ k≤p.height j
  | .topEnd j | .bottom j _ => j<p.gaps

def freeLocation (p : Layout) : FreeKey → Face × Nat
  | .cap false k => (.left,5-k)
  | .cap true k => (.right,k+1)
  | .ear j a k => (.ear j a,k+1)
  | .top j k => (.base j,2*k+1)
  | .topEnd j => (.base j,2*p.height j+2)
  | .bottom j true => (.base j,2*p.height j+4)
  | .bottom j false => (.base j,2*p.height j+5)

def freeName (p : Layout) : Face → Nat → FreeKey
  | .left,i => .cap false (5-i)
  | .right,i => .cap true (i-1)
  | .ear j a,i => .ear j a (i-1)
  | .base j,i =>
    if i=2*p.height j+5 then .bottom j false
    else if i=2*p.height j+4 then .bottom j true
    else if i=2*p.height j+2 then .topEnd j
    else .top j (i/2)

/-- The inner cap boundary at left travels bottom-to-top on the outer path.
The lower side of a base cell is read right-to-left. -/
def reversedFree : FreeKey → Bool
  | .cap false _ | .bottom _ _ => true
  | _ => false

private theorem valid_location (p : Layout) (k : FreeKey) (valid : validFree p k) :
    let s := freeLocation p k
    (p.validFace s.1 ∧ s.2<p.size s.1) ∧ owner p s.1 s.2=none ∧ freeName p s.1 s.2=k := by
  cases k with
  | cap right k =>
    change k < 5 at valid
    cases right <;> simp [freeLocation,Layout.validFace,Layout.size,owner,freeName] <;> omega
  | ear j a k =>
    obtain ⟨hj,ha,hk⟩ := valid
    simp [freeLocation, Layout.validFace,Layout.size,owner,freeName,hj,ha]
    omega
  | top j k =>
    obtain ⟨hj,hk⟩ := valid
    have h5 : 2*k+1 ≠ 2*p.height j+5 := by omega
    have h4 : 2*k+1 ≠ 2*p.height j+4 := by omega
    have h3 : 2*k+1 ≠ 2*p.height j+3 := by omega
    have h2 : 2*k+1 ≠ 2*p.height j+2 := by omega
    have odd : (2*k+1)%2≠0 := by omega
    simp only [freeLocation, Layout.validFace, Layout.size, owner, freeName,
      if_neg h5, if_neg h4, if_neg h3, if_neg h2, if_neg (by omega : 2*k+1 ≠ 0),
      if_neg (by omega : ¬((2*k+1)%2=0 ∧ 2*k+1≤2*p.height j)), hj, true_and,
      FreeKey.top.injEq]
    omega
  | topEnd j =>
    change j<p.gaps at valid
    simp [freeLocation, Layout.validFace,Layout.size,owner,freeName,valid] <;> omega
  | bottom j right =>
    change j<p.gaps at valid
    cases right <;> simp [freeLocation, Layout.validFace,Layout.size,owner,freeName,valid] <;> omega

private theorem exposed_name (p : Layout) (s : Side p) (exposed : owner p s.val.1 s.val.2=none) :
    validFree p (freeName p s.val.1 s.val.2) ∧
    freeLocation p (freeName p s.val.1 s.val.2)=s.val := by
  obtain ⟨⟨f,i⟩,hf,hi⟩ := s
  cases f with
  | left | right | ear _ _ =>
    simp [owner] at exposed
    simp [Layout.validFace,Layout.size] at hf hi
    simp [freeName,validFree,freeLocation] <;> grind
  | base j =>
    change j<p.gaps at hf
    change i<2*p.height j+6 at hi
    simp only [owner] at exposed
    split at exposed <;> try contradiction
    split at exposed <;> try contradiction
    split at exposed <;> try contradiction
    by_cases h5 : i=2*p.height j+5
    · simp [freeName,h5,validFree,freeLocation,hf]
    by_cases h4 : i=2*p.height j+4
    · simp [freeName,h4,validFree,freeLocation,hf] at *
    by_cases h2 : i=2*p.height j+2
    · simp [freeName,h2,validFree,freeLocation,hf] at *
    simp [freeName,h5,h4,h2,validFree,freeLocation,hf]
    omega

abbrev NamedFree (p : Layout) := {k : FreeKey // validFree p k}
abbrev NamedJoin (p : Layout) := {j : Join // p.validJoin j}
abbrev Edge (p : Layout) := Sum (NamedFree p) (NamedJoin p)

theorem free_complete (p : Layout) (x : Exposed (binary p)) :
    ∃ k : NamedFree p, freeLocation p k.val=x.val.val := by
  have no : owner p x.val.val.1 x.val.val.2=none := by
    have h := x.property
    change (owner p x.val.val.1 x.val.val.2).isSome=false at h
    cases eq : owner p x.val.val.1 x.val.val.2 <;> simp_all
  exact ⟨⟨_,(exposed_name p x.val no).1⟩,(exposed_name p x.val no).2⟩

theorem owner_free (p : Layout) (k : FreeKey) (h : validFree p k) :
    owner p (freeLocation p k).1 (freeLocation p k).2=none :=
  (valid_location p k h).2.1

def freeSide (p : Layout) (k : NamedFree p) : Side p :=
  ⟨freeLocation p k.val,(valid_location p k.val k.property).1⟩

theorem free_unglued (p : Layout) (k : NamedFree p) : (binary p).glued (freeSide p k) = false := by
  change (owner p (freeLocation p k.val).1 (freeLocation p k.val).2).isSome = false
  simp [(valid_location p k.val k.property).2.1]

def joinSide (p : Layout) (j : NamedJoin p) (b : Bool) : Side p :=
  ⟨locate p j.val b,locate_valid p j.val j.property b⟩

/-- False bank is top-to-bottom on a rung and X-to-Y on an ear chord;
the true bank traverses that directed side in reverse. -/
def twist (reverse direction : Bool) := xor reverse direction

structure IncidenceOrientation (p : Layout) where
  arrow : Side p → Bool
  opposite (s : Side p) : (binary p).glued s → arrow ((binary p).mate s) = !(arrow s)

def read (p : Layout) (φ : IncidenceOrientation p) : Edge p → Bool
  | .inl k => twist (reversedFree k.val) (φ.arrow (freeSide p k))
  | .inr j => φ.arrow (joinSide p j false)

def address (p : Layout) (s : Side p) : Edge p × Bool :=
  match h : owner p s.val.1 s.val.2 with
  | some (j,b) => (.inr ⟨j,(owner_spec p s j b h).1⟩,b)
  | none =>
    let k := freeName p s.val.1 s.val.2
    (.inl ⟨k,(exposed_name p s h).1⟩,reversedFree k)

theorem address_join (p : Layout) (j : NamedJoin p) (b : Bool) :
    address p (joinSide p j b) = (.inr j,b) := by
  have h : owner p (joinSide p j b).val.1 (joinSide p j b).val.2=some (j.val,b) :=
    owner_locate p j.val j.property b
  unfold address
  split <;> simp_all <;> grind

theorem address_free (p : Layout) (k : NamedFree p) :
    address p (freeSide p k) = (.inl k,reversedFree k.val) := by
  have eq := (valid_location p k.val k.property).2
  have name : freeName p (freeSide p k).val.1 (freeSide p k).val.2=k.val := eq.2
  have h : owner p (freeSide p k).val.1 (freeSide p k).val.2=none := eq.1
  unfold address
  split <;> simp_all

private theorem mate_join (p : Layout) (j : NamedJoin p) (b : Bool) :
    (binary p).mate (joinSide p j b)=joinSide p j (!b) := by
  change mate p (joinSide p j b)=_
  have code : owner p (joinSide p j b).val.1 (joinSide p j b).val.2=some (j.val,b) :=
    owner_locate p j.val j.property b
  unfold mate
  split
  · rename_i h
    have impossible := code.symm.trans h
    contradiction
  · rename_i j' b' h
    obtain ⟨eqJ,eqB⟩ := Prod.mk.inj (Option.some.inj (code.symm.trans h))
    exact Subtype.ext (by simp [joinSide,eqJ,eqB])

private theorem twist_twice (b t : Bool) : twist b (twist b t)=t := by cases b <;> cases t <;> rfl

def realize (p : Layout) (arrows : Edge p → Bool) : IncidenceOrientation p where
  arrow s := twist (address p s).2 (arrows (address p s).1)
  opposite s hg := by
    cases eq : owner p s.val.1 s.val.2 with
    | none => simp [binary,isGlued,eq] at hg
    | some jb =>
      obtain ⟨j,b⟩ := jb
      let key : NamedJoin p := ⟨j,(owner_spec p s j b eq).1⟩
      have hs : s=joinSide p key b := Subtype.ext (owner_spec p s j b eq).2.symm
      rw [hs,mate_join,address_join,address_join]
      cases b <;> simp [twist]

theorem read_realize (p : Layout) (a : Edge p → Bool) : read p (realize p a)=a := by
  funext e
  cases e with
  | inl k => simp [read,realize,address_free,twist_twice]
  | inr j => simp [read,realize,address_join,twist]

theorem realize_read (p : Layout) (φ : IncidenceOrientation p) : realize p (read p φ)=φ := by
  have arrows : (realize p (read p φ)).arrow = φ.arrow := by
    funext s
    cases eq : owner p s.val.1 s.val.2 with
    | none =>
      let k : NamedFree p := ⟨_,(exposed_name p s eq).1⟩
      have hs : s=freeSide p k := Subtype.ext (exposed_name p s eq).2.symm
      rw [hs]
      simp [realize,address_free,read,twist_twice]
    | some jb =>
      obtain ⟨j,r⟩ := jb
      let key : NamedJoin p := ⟨j,(owner_spec p s j r eq).1⟩
      have hs : s=joinSide p key r := Subtype.ext (owner_spec p s j r eq).2.symm
      rw [hs]
      have g : (binary p).glued (joinSide p key false) := by
        change (owner p (locate p key.val false).1 (locate p key.val false).2).isSome = true
        rw [owner_locate p key.val key.property]
        rfl
      have both := φ.opposite (joinSide p key false) g
      rw [mate_join] at both
      change φ.arrow (joinSide p key true) = !(φ.arrow (joinSide p key false)) at both
      cases r <;> simp [realize,address_join,read,twist,both]
  have ext (x y : IncidenceOrientation p) (h : x.arrow=y.arrow) : x=y := by cases x; cases y; simp_all
  exact ext _ _ arrows

end MuThree.BinaryGeometry.Numbering
