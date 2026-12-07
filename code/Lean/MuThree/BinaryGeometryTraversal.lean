import MuThree.BinaryGeometryPieces

/-! The actual side directions, read left to right, define a capped rail
assignment. The traversal proves that the outgoing port of each piece is
the physical incoming port of the next one, for every binary word. -/
namespace MuThree.BinaryGeometry.Traversal
open BinaryRail MuThree.BinaryGeometry.Cells MuThree.BinaryGeometry.Numbering
open MuThree.BinaryGeometry.Incidence MuThree.BinaryGeometry.Fitting
open MuThree.BinaryGeometry.Schedule MuThree.BinaryGeometry.Pieces

abbrev Cursor := Nat × Nat

def source (p : Layout) : Tag → Cursor
  | .A j k => (j,k)
  | .D j => (j,p.height j)

def target : Tag → Cursor
  | .A j k => (j,k+1)
  | .D j => (j+1,0)

inductive Walk (p : Layout) (s : Cursor) : List Tag → Cursor → Prop where
  | nil : Walk p s [] s
  | step {ts : List Tag} (t : Tag) : Walk p s ts (source p t) → Walk p s (t::ts) (target t)

theorem Walk.join {p : Layout} {s m e : Cursor} {xs ys : List Tag}
    (x : Walk p s xs m) (y : Walk p m ys e) : Walk p s (ys++xs) e := by
  induction y with
  | nil => exact x
  | step t _ ih => exact Walk.step t ih

theorem walk_ears (p : Layout) (j h : Nat) : Walk p (j,0) (ears j h).reverse (j,h) := by
  induction h with
  | zero => exact Walk.nil
  | succ h ih =>
    simpa [ears,List.range_succ] using (Walk.step (.A j h) ih)

theorem walk_tags (p : Layout) (j h : Nat) (hs : List Nat)
    (heightsAt : ∀ i v, (h::hs)[i]?=some v → p.height (j+i)=v) :
    Walk p (j,0) (tags j (h::hs)).reverse (j+hs.length,p.height (j+hs.length)) := by
  have current : p.height j=h := by simpa using heightsAt 0 h rfl
  induction hs generalizing j h with
  | nil => simpa [tags,current] using walk_ears p j h
  | cons k ks ih =>
    have next : ∀ i v, (k::ks)[i]?=some v → p.height ((j+1)+i)=v := by
      intro i v hv
      have H := heightsAt (i+1) v (by simpa using hv)
      simpa [Nat.add_assoc,Nat.add_comm 1 i] using H
    have finish := ih (j+1) k next (by simpa using next 0 k rfl)
    have first : Walk p (j,0) (ears j h).reverse (source p (.D j)) := by simpa [source,current] using walk_ears p j h
    have both := (Walk.step (.D j) first).join finish
    simpa [tags,Nat.add_assoc,Nat.add_comm 1 ks.length] using both

def backwards (w : List Move) := (phases w).reverse

theorem walk_word (w : List Move) :
    let p := ofWord w
    Walk p (0,0) (backwards w) (p.gaps-1,p.height (p.gaps-1)) := by
  cases eq : runs w with
  | mk h hs =>
    have vals : ∀ i v, (h::hs)[i]?=some v → (ofWord w).height (0+i)=v := by
      intro i v hv
      simp [ofWord,heights,eq,hv]
    simpa [backwards,phases,ofWord,heights,eq] using walk_tags (ofWord w) 0 h hs vals

def readPrefix (p : Layout) (a : Arrows) : (ts : List Tag) → Prefix (ts.map Tag.move)
  | [] => .left (port a 0 0) (code a (capNames p false))
  | t::ts => .add t.move (readPrefix p a ts) (after a t) (code a (innerNames t))

theorem read_port (p : Layout) (a : Arrows) {ts : List Tag} {c : Cursor}
    (h : Walk p (0,0) ts c) : (readPrefix p a ts).port=port a c.1 c.2 := by
  cases h with
  | nil => rfl
  | step t _ => cases t <;> rfl

private theorem before_source (p : Layout) (a : Arrows) (t : Tag) :
    port a (source p t).1 (source p t).2=before p a t := by cases t <;> rfl

theorem valid_read (p : Layout) (a : Arrows) {ts : List Tag} {c : Cursor}
    (h : Walk p (0,0) ts c) : (readPrefix p a ts).Valid := by
  induction h with
  | nil => exact pack_bound _
  | step t hw ih =>
    refine ⟨ih,?_,?_⟩
    · cases t <;> exact pack_bound _
    · intro e
      rw [read_port p a hw,before_source]
      cases t <;> cases e <;> rfl

private theorem nonnegative_append (xs ys : List Star) :
    nonnegative (xs++ys) ↔ nonnegative xs ∧ nonnegative ys := List.forall_mem_append

theorem prefix_stars (p : Layout) (a : Arrows) {ts : List Tag} {c : Cursor}
    (h : Walk p (0,0) ts c) :
    nonnegative (readPrefix p a ts).stars ↔ (nonnegative (capStars (port a 0 0) (code a (capNames p false))) ∧
      ∀ t∈ts, nonnegative (moveStars t.move (before p a t) (after a t) (code a (innerNames t)))) := by
  induction h with
  | nil => simp [readPrefix,Prefix.stars]
  | step t hw ih =>
    rw [readPrefix,Prefix.stars,nonnegative_append,ih,read_port p a hw,before_source]
    simp only [List.forall_mem_cons]
    exact ⟨fun h => ⟨h.1.1,h.2,h.1.2⟩,fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩⟩

theorem back_moves (w : List Move) : (backwards w).map Tag.move=w.reverse := by simp [backwards,phase_moves]

def assignmentOf (p : Layout) (ts : List Tag) (a : Arrows) : Assignment ((ts.map Tag.move).reverse) :=
  ⟨(List.reverse_reverse _).symm ▸ readPrefix p a ts,lastPort p a,code a (capNames p true)⟩

theorem read_fits (w : List Move) (a : Arrows) :
    (∀ k, validFree (ofWord w) k → atKey (ofWord w) a k) ↔
    (assignmentOf (ofWord w) (backwards w) a).Fits := by
  let p := ofWord w
  let ts := backwards w
  have walk := walk_word w
  change Walk p (0,0) ts (p.gaps-1,p.height (p.gaps-1)) at walk
  rw [← level_fits_iff]
  change (∀ k, validFree p k → atKey p a k) ↔ _
  rw [cover]
  simp only [left_stars,right_stars,last_stars]
  have internal : (∀ t, validTag p t → ∀ k∈innerKeys t, atKey p a k) ↔
      ∀ t∈ts, nonnegative (moveStars t.move (before p a t) (after a t) (code a (innerNames t))) := by
    have valid (t : Tag) : t∈ts ↔ validTag p t := by simpa [ts,backwards,p] using phase_iff w t
    exact ⟨fun all t ht => (inner_stars _ _ _ ((valid t).mp ht)).mp (all t ((valid t).mp ht)),
      fun all t hv => (inner_stars _ _ _ hv).mpr (all t ((valid t).mpr hv))⟩
  rw [internal]
  let r := readPrefix p a ts
  have strip (ws ws' : List Move) (e : ws=ws') (s : Prefix ws) :
      (e ▸ s : Prefix ws').Valid=s.Valid ∧ (e ▸ s : Prefix ws').port=s.port ∧
      (e ▸ s : Prefix ws').stars=s.stars := by cases e; exact ⟨rfl,rfl,rfl⟩
  obtain ⟨valid,pr,st⟩ := strip _ _ (List.reverse_reverse (ts.map Tag.move)).symm r
  unfold Assignment.FittingLevels Assignment.Valid Assignment.stars assignmentOf
  dsimp only
  rw [valid,pr,st]
  simp only [r,nonnegative_append,valid_read p a walk,true_and,prefix_stars p a walk,read_port p a walk]
  have small : code a (capNames p true)<64 := pack_bound _
  grind

end MuThree.BinaryGeometry.Traversal
