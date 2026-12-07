import MuThree.BinaryGeometryMarked

/-! ## The exterior is a single face

A value constant along the exposed rim extends to each polygon corner.
It is constant across each exposed side. A leaf polygon has just one
glued side, so its two endpoints also have equal values. Eliminate the
ears and the left cap in this way, and then eliminate the base polygons
in order from left to right. This proves the connectedness of the rim
for arbitrary run lengths without assuming planarity or a particular
number of boundary components.
-/

namespace MuThree.BinaryGeometry.Rim

open MuThree.BinaryGeometry.Disk MuThree.BinaryGeometry.Cells

def anchor (c : Disk.Cells I) (i : I) : Exposed c :=
  if h : c.glued i then ⟨c.next (c.mate i),c.isolated_next _ (by simpa [c.glued_mate] using h)⟩
  else ⟨i,by simpa using h⟩

def value (c : Disk.Cells I) (χ : Exposed c → A) (i : I) := χ (anchor c i)

def stable (c : Disk.Cells I) (χ : Exposed c → A) (i : I) : Prop :=
  value c χ i = value c χ (c.next i)

theorem same_corner (c : Disk.Cells I) (χ : Exposed c → A) (i : I) (g : c.glued i) :
    value c χ i = value c χ (c.next (c.mate i)) := by
  have gluedMate : c.glued (c.mate i) := by simpa [c.glued_mate] using g
  simp [value,anchor,g,c.isolated_next _ gluedMate]

theorem stable_mate (c : Disk.Cells I) (χ : Exposed c → A) (i : I) (g : c.glued i)
    (h : stable c χ i) : stable c χ (c.mate i) := by
  have mateCorner := same_corner c χ (c.mate i) (by simpa [c.glued_mate] using g)
  rw [c.mate_mate] at mateCorner
  exact mateCorner.trans (h.symm.trans (same_corner c χ i g))

theorem stable_exposed (c : Disk.Cells I) (χ : Exposed c → A)
    (h : ∀ x, χ (c.rimNext x)=χ x) (i : I) (free : c.glued i=false) :
    stable c χ i := by
  let x : Exposed c := ⟨i,free⟩
  have back := h (c.rimPrev x)
  rw [rimNext_prev] at back
  change χ (anchor c i) = χ (anchor c (c.next i))
  have hi : anchor c i=x := by simp [anchor,free,x]
  rw [hi]
  exact back

private theorem equal_interval (f : Nat → A) (a b : Nat) (le : a≤b)
    (edges : ∀ i, a≤i → i<b → f i=f (i+1)) : f a=f b := by
  induction b with
  | zero => exact congrArg f (by omega : a=0)
  | succ b ih =>
    by_cases eq : a=b+1
    · rw [eq]
    · exact (ih (by omega) (fun i lo hi => edges i lo (by omega))).trans (edges b (by omega) (by omega))

private theorem one_missing (f : Nat → A) (n r : Nat) (hr : r<n) (wrap : f n=f 0)
    (edges : ∀ i<n, i≠r → f i=f (i+1)) : f r=f (r+1) := by
  have h0 := equal_interval f 0 r (by omega) (fun i _ hi => edges i (by omega) (by omega))
  have h1 := equal_interval f (r+1) n (by omega) (fun i lo hi => edges i hi (by omega))
  exact h0.symm.trans (wrap.symm.trans h1.symm)

def side (p : Layout) (f : Face) (hf : p.validFace f) (i : Nat) : Side p :=
  ⟨(f,i % p.size f),hf,Nat.mod_lt _ (by cases f <;> simp [Layout.size])⟩

theorem side_at (p : Layout) (f : Face) (hf : p.validFace f) (i : Nat) (hi : i<p.size f) :
    (side p f hf i).val=(f,i) := by simp [side,Nat.mod_eq_of_lt hi]

theorem next_side (p : Layout) (f : Face) (hf : p.validFace f) (i : Nat) :
    (binary p).next (side p f hf i) = side p f hf (i+1) := by
  apply Subtype.ext
  change (f, advance (p.size f) (i%p.size f)) = (f,(i+1)%p.size f)
  have pos : 0<p.size f := by cases f <;> simp [Layout.size]
  have bound := Nat.mod_lt i pos
  rw [←Nat.mod_add_mod i (p.size f) 1]
  simp only [advance, Prod.mk.injEq, true_and]
  split
  · exact (Nat.mod_eq_of_lt (by omega)).symm
  · have eq : i%p.size f+1 = p.size f := by omega
    simp [eq]

private theorem missing_side (p : Layout) (χ : Exposed (binary p) → A)
    (f : Face) (hf : p.validFace f) (r : Nat) (hr : r<p.size f)
    (known : ∀ i<p.size f, i≠r → stable (binary p) χ (side p f hf i)) :
    stable (binary p) χ (side p f hf r) := by
  let v i := value (binary p) χ (side p f hf i)
  have wrap : v (p.size f)=v 0 := by simp [v,side]
  have edges (i : Nat) (hi : i<p.size f) (different : i≠r) : v i=v (i+1) := by
    simpa [stable,next_side,v] using known i hi different
  simpa [stable,next_side,v] using one_missing v _ r hr wrap edges

/-- Each cap and each ear has precisely one glued side. -/
private theorem leaf_sides (p : Layout) (χ : Exposed (binary p) → A)
    (rim : ∀ x, χ ((binary p).rimNext x)=χ x) (f : Face) (hf : p.validFace f)
    (leaf : ∀ j, f ≠ .base j) (i : Nat) (hi : i<p.size f) :
    stable (binary p) χ (side p f hf i) := by
  have nonzero (k : Nat) (hk : k<p.size f) (ne : k≠0) : stable (binary p) χ (side p f hf k) := by
    apply stable_exposed _ _ rim
    change (owner p (side p f hf k).val.1 (side p f hf k).val.2).isSome=false
    rw [side_at p f hf k hk]
    cases f <;> simp_all [owner]
  by_cases eq : i=0
  · subst i
    exact missing_side p χ f hf 0 hi nonzero
  · exact nonzero i hi eq

private theorem known_from_other (p : Layout) (χ : Exposed (binary p) → A) (s : Side p)
    (j : Join) (b : Bool) (h : owner p s.val.1 s.val.2 = some (j,b))
    (other : stable (binary p) χ
      ⟨locate p j (!b), locate_valid p j (owner_spec p s j b h).1 (!b)⟩) :
    stable (binary p) χ s := by
  have otherEq : (binary p).mate s =
      ⟨locate p j (!b), locate_valid p j (owner_spec p s j b h).1 (!b)⟩ := by
    change mate p s=_
    unfold mate
    split <;> simp_all <;> grind
  rw [←otherEq] at other
  have g : (binary p).glued s := by simp [binary,isGlued,h]
  simpa [(binary p).mate_mate] using stable_mate (binary p) χ ((binary p).mate s)
    (by simpa [(binary p).glued_mate] using g) other

private theorem all_base (p : Layout) (χ : Exposed (binary p) → A)
    (rim : ∀ x, χ ((binary p).rimNext x)=χ x) (j : Nat) (hj : j<p.gaps)
    (i : Nat) (hi : i<p.size (.base j)) : stable (binary p) χ (side p (.base j) hj i) := by
  induction j using Nat.strongRecOn generalizing i with
  | _ j ih =>
    let H := p.height j
    have known (k : Nat) (hk : k<p.size (.base j)) (ne : k≠2*H+3) :
        stable (binary p) χ (side p (.base j) hj k) := by
      let s := side p (.base j) hj k
      have atK := side_at p (.base j) hj k hk
      by_cases zero : k=0
      · subst k
        have code : owner p s.val.1 s.val.2=some (.rung j,true) := by rw [atK]; simp [owner]
        apply known_from_other p χ s (.rung j) true code
        cases j with
        | zero =>
          exact leaf_sides p χ rim .left trivial (by simp) 0 (by simp [Layout.size])
        | succ j =>
          have prev := ih j (by omega) (by omega) (2*p.height j+3) (by simp [Layout.size])
          simpa [locate,side,Layout.size, Nat.mod_eq_of_lt (show 2*p.height j+3 < 2*p.height j+6 by omega)] using prev
      · by_cases ear : k%2=0 ∧ k≤2*H
        · have code : owner p s.val.1 s.val.2=some (.ear j (k/2-1),false) := by
            rw [atK]; simp [owner,zero,ne,ear,H] at *
          apply known_from_other p χ s _ false code
          exact leaf_sides p χ rim (.ear j (k/2-1)) (by exact ⟨hj,by dsimp [H] at *; omega⟩)
            (by simp) 0 (by simp [Layout.size])
        · apply stable_exposed _ _ rim
          change (owner p s.val.1 s.val.2).isSome=false
          rw [atK]
          simp [owner,zero,ne,ear,H] at *
    by_cases eq : i=2*H+3
    · subst i
      exact missing_side p χ (.base j) hj _ hi known
    · exact known i hi eq

private theorem all_sides (p : Layout) (χ : Exposed (binary p) → A)
    (rim : ∀ x, χ ((binary p).rimNext x)=χ x) (s : Side p) : stable (binary p) χ s := by
  obtain ⟨⟨f,i⟩,hf,hi⟩ := s
  have eq : (⟨(f,i),hf,hi⟩ : Side p) = side p f hf i := Subtype.ext (side_at p f hf i hi).symm
  rw [eq]
  cases f with
  | base j => exact all_base p χ rim j hf i hi
  | left | right | ear _ _ => exact leaf_sides p χ rim _ hf (by simp) i hi

private def representative (p : Layout) (χ : Exposed (binary p) → A)
    (f : Face) (hf : p.validFace f) := value (binary p) χ (side p f hf 0)

private theorem face_constant (p : Layout) (χ : Exposed (binary p) → A)
    (rim : ∀ x, χ ((binary p).rimNext x)=χ x) (s : Side p) :
    value (binary p) χ s = representative p χ s.val.1 s.property.1 := by
  let f := s.val.1
  let hf := s.property.1
  have changes (k : Nat) : value (binary p) χ (side p f hf k) =
      value (binary p) χ (side p f hf (k+1)) := by
    simpa only [stable,next_side] using all_sides p χ rim (side p f hf k)
  have h := (equal_interval (fun k => value (binary p) χ (side p f hf k))
      0 s.val.2 (by omega) (fun k _ _ => changes k)).symm
  have eq : side p f hf s.val.2 = s := Subtype.ext (side_at p _ _ _ s.property.2)
  rw [eq] at h
  exact h

private theorem bridge (p : Layout) (χ : Exposed (binary p) → A)
    (rim : ∀ x, χ ((binary p).rimNext x)=χ x) (j : Join) (valid : p.validJoin j) :
    representative p χ (locate p j false).1 (locate_valid p j valid false).1 =
    representative p χ (locate p j true).1 (locate_valid p j valid true).1 := by
  let s : Side p := ⟨locate p j false,locate_valid p j valid false⟩
  let t : Side p := ⟨locate p j true,locate_valid p j valid true⟩
  have eq : (binary p).mate s=t := by
    change mate p s=t
    unfold mate
    have code : owner p s.val.1 s.val.2=some (j,false) := owner_locate p j valid false
    split <;> simp_all [s,t] <;> grind
  have hg : (binary p).glued s := by
    change (owner p (locate p j false).1 (locate p j false).2).isSome=true
    rw [owner_locate p j valid]
    rfl
  have link := same_corner (binary p) χ s hg
  rw [eq] at link
  exact (face_constant p χ rim s).symm.trans
    (link.trans ((all_sides p χ rim t).symm.trans (face_constant p χ rim t)))

theorem rim_values_constant (p : Layout) (χ : Exposed (binary p) → A)
    (rim : ∀ x, χ ((binary p).rimNext x)=χ x) (x y : Exposed (binary p)) : χ x=χ y := by
  have base (j : Nat) (hj : j<p.gaps) :
      representative p χ (.base j) hj = representative p χ .left trivial := by
    induction j with
    | zero =>
      have e := bridge p χ rim (.rung 0) (Nat.zero_le _)
      simpa [locate,show 0 ≠ p.gaps by omega] using e.symm
    | succ j ih =>
      have e := bridge p χ rim (.rung (j+1)) (by change j+1≤p.gaps; omega)
      have ne : j+1≠p.gaps := by omega
      simpa [locate,ne] using e.symm.trans (ih (by omega))
  have all (f : Face) (hf : p.validFace f) :
      representative p χ f hf = representative p χ .left trivial := by
    cases f with
    | left => rfl
    | base j => exact base j hf
    | right =>
      have e := bridge p χ rim (.rung p.gaps) (Nat.le_refl _)
      have pos := p.nonempty
      simp [locate,show p.gaps≠0 by omega] at e
      exact e.symm.trans (base (p.gaps-1) (by omega))
    | ear j k =>
      have e := bridge p χ rim (.ear j k) hf
      exact e.symm.trans (base j hf.1)
  have each (z : Exposed (binary p)) : χ z = representative p χ .left trivial := by
    have h := (face_constant p χ rim z.val).trans (all z.val.val.1 z.val.property.1)
    simpa [value,anchor,z.property] using h
  exact (each x).trans (each y).symm

/-- Face orbits use both directions of a permutation; traversal can start
at any exposed side. -/
inductive OnRim (p : Layout) (x : Exposed (binary p)) : Exposed (binary p) → Prop where
  | start : OnRim p x x
  | next {y} : OnRim p x y → OnRim p x ((binary p).rimNext y)
  | prev {y} : OnRim p x y → OnRim p x ((binary p).rimPrev y)

theorem single_exterior_rim (p : Layout) (x y : Exposed (binary p)) : OnRim p x y := by
  have move (z : Exposed (binary p)) : OnRim p x ((binary p).rimNext z) = OnRim p x z := by
    apply propext
    constructor
    · intro h
      simpa [rimPrev_next] using OnRim.prev h
    · exact OnRim.next
  have eq := rim_values_constant p (OnRim p x) move x y
  exact eq.mp OnRim.start

end MuThree.BinaryGeometry.Rim
