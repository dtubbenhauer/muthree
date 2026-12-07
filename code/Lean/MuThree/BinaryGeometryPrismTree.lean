import MuThree.BinaryGeometryPrismCut

/-! The polygon adjacency graph is a tree: deleting any named join
separates its descendants from its ancestors, and that join is the only
one crossing the partition. The corresponding physical half-edge cut has
one rung and two rim segments with the three signs forced by the prism. -/
namespace MuThree.BinaryGeometry.PrismTree
open BinaryRail MuThree.BinaryGeometry.Cells MuThree.BinaryGeometry.Web MuThree.BinaryGeometry.Disk
open MuThree.BinaryGeometry.Numbering MuThree.BinaryGeometry.PrismCut

/-- The descendants on the right of a rung, or the single attached ear. -/
def branch : Join → Face → Bool
  | .ear j t,.ear g k => decide (j=g ∧ t=k)
  | .ear _ _,_ => false
  | .rung _,.left => false
  | .rung _,.right => true
  | .rung i,.base j | .rung i,.ear j _ => decide (i≤j)

theorem separate (p : Layout) (cut seam : Join) (hc : p.validJoin cut) (hs : p.validJoin seam) :
    branch cut (locate p seam false).1 ≠ branch cut (locate p seam true).1 ↔ cut=seam := by
  have pos := p.nonempty
  have pn : p.gaps≠0 := by omega
  have np : 0≠p.gaps := Ne.symm pn
  cases cut with
  | ear j t => cases seam with
    | ear g k => simp [locate,branch]
    | rung i => by_cases l : i=0 <;> by_cases r : i=p.gaps <;> simp [locate,branch,l,r,pn,np]
  | rung i => cases seam with
    | ear g k => simp [locate,branch]
    | rung j =>
      change i≤p.gaps at hc; change j≤p.gaps at hs
      by_cases l : j=0 <;> by_cases r : j=p.gaps <;>
        by_cases a : i≤j-1 <;> by_cases b : i≤j <;> simp [locate,branch,l,r,a,b,pn,np] <;> omega

/-- Every nonroot face has exactly one incoming join. -/
def parentJoin (p : Layout) : Face → Option Join
  | .left => none | .right => some (.rung p.gaps)
  | .base j => some (.rung j) | .ear j t => some (.ear j t)

def depth (p : Layout) : Face → Nat
  | .left => 0 | .right => p.gaps+1 | .base j => j+1 | .ear j _ => j+2

theorem parent_at (p : Layout) (j : Join) (hv : p.validJoin j) :
    parentJoin p (locate p j true).1=some j ∧
      depth p (locate p j true).1=depth p (locate p j false).1+1 := by
  have pos := p.nonempty
  have pn : p.gaps≠0 := by omega
  have np : 0≠p.gaps := Ne.symm pn
  cases j with
  | ear j t => simp [parentJoin,locate,depth]
  | rung j =>
    by_cases l : j=0 <;> by_cases r : j=p.gaps <;>
      simp [parentJoin,locate,depth,l,r,pn,np] <;> omega

theorem parent_of_face (p : Layout) (f : Face) (v : p.validFace f) (ne : f≠.left) :
    ∃ j, p.validJoin j ∧ parentJoin p f=some j ∧ (locate p j true).1=f := by
  cases f with
  | left => contradiction
  | right => exact ⟨.rung p.gaps,Nat.le_refl _,rfl,by simp [locate]⟩
  | ear j k => exact ⟨.ear j k,v,rfl,rfl⟩
  | base j =>
    change j<p.gaps at v
    exact ⟨.rung j,Nat.le_of_lt v,rfl,by simp [locate,show j≠p.gaps by omega]⟩

def place : Band (Side p) → Face | .inner i | .outer i => i.val.1

private theorem prism_place (p : Layout) (h : Flag (Side p)) :
    place (prism (binary p) h).1=place h.1 := by
  obtain ⟨n,k⟩ := h
  cases n <;> cases k <;> rfl

def gate (p : Layout) (j : NamedJoin p) (b : Bool) (k : Port) : Flag (Side p) :=
  prism (binary p) (.outer (joinSide p j b),k)

private theorem glue_join (p : Layout) (j : NamedJoin p) (b : Bool) :
    (binary p).glued (joinSide p j b)=true := by
  change (owner p _ _).isSome=true
  rw [show (joinSide p j b).val=locate p j.val b from rfl]
  simp [owner_locate p j.val j.property b]

private theorem mate_join (p : Layout) (j : NamedJoin p) (b : Bool) :
    (binary p).mate (joinSide p j b)=joinSide p j (!b) := by
  change mate p (joinSide p j b)=_
  unfold mate
  have own : owner p (joinSide p j b).val.1 (joinSide p j b).val.2=some (j.val,b) := owner_locate p j.val j.property b
  split
  · rename_i h
    have bad := own.symm.trans h
    contradiction
  · rename_i j' b' h
    have eq := Option.some.inj (own.symm.trans h)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rfl

/-- Three physical seams per join, with explicit partner on the other bank. -/
theorem gate_partner (p : Layout) (j : NamedJoin p) (b : Bool) (k : Port) :
    splice (binary p) (binary p).glued (gate p j b k)=gate p j (!b) (flipPort k) := by
  simp [splice,gate,prism_twice,bridge,glue_join,mate_join]

theorem gate_survives (p : Layout) (j : NamedJoin p) (b : Bool) (k : Port) :
    ∃ h : HalfEdge (Disk.Dart (binary p)), liftFlag (binary p) h=gate p j b k := by
  let c := binary p
  let i := joinSide p j b
  have g : c.glued i := glue_join p j b
  cases k with
  | across => exact ⟨(.inside i,.across),rfl⟩
  | forward => exact ⟨(.rim ⟨c.prev i,c.isolated_prev i g⟩,.backward),rfl⟩
  | backward => exact ⟨(.rim ⟨c.next i,c.isolated_next i g⟩,.forward),rfl⟩

theorem gate_injective (p : Layout) (j : NamedJoin p) (b : Bool) (k k' : Port)
    (same : gate p j b k=gate p j b k') : k=k' := by
  have eq := congrArg (prism (binary p)) same
  simpa [gate,prism_twice] using eq

theorem gate_place (p : Layout) (j : NamedJoin p) (b : Bool) (k : Port) :
    place (gate p j b k).1=(locate p j.val b).1 := prism_place p (.outer (joinSide p j b),k)

theorem gate_split (p : Layout) (j : NamedJoin p) (b : Bool) (k : Port) :
    branch j.val (place (gate p j b k).1) ≠ branch j.val (place (gate p j (!b) (flipPort k)).1) := by
  simp only [gate_place]
  have h := (separate p j.val j.val j.property j.property).mpr rfl
  cases b with | false => exact h | true => exact h.symm

/-- The only half-edges crossing the partition are these three, viewed
from one of the two banks. This is the separator of the actual closed web. -/
theorem crosses_iff_gate (p : Layout) (j : NamedJoin p) (h : Flag (Side p)) :
    branch j.val (place h.1)≠branch j.val (place (splice (binary p) (binary p).glued h).1) ↔
      ∃ b k, h=gate p j b k := by
  constructor
  · intro cross
    have physical := cross
    have source := prism_place p h
    cases eq : prism (binary p) h with
    | mk q k =>
      rw [eq] at source
      simp only [splice,eq] at cross
      cases q with
      | inner s => exact (cross (congrArg (branch j.val) source.symm)).elim
      | outer s =>
        cases ow : owner p s.val.1 s.val.2 with
        | none =>
          have ng : (binary p).glued s=false := by change (owner p _ _).isSome=false; simp [ow]
          simp only [bridge,ng,Bool.false_eq_true,↓reduceIte] at cross
          exact (cross (congrArg (branch j.val) source.symm)).elim
        | some jb =>
          obtain ⟨other,b⟩ := jb
          have spec := owner_spec p s other b ow
          let o : NamedJoin p := ⟨other,spec.1⟩
          have here : s=joinSide p o b := Subtype.ext spec.2.symm
          have raw : h=gate p o b k := by
            apply (congrArg (prism (binary p)) eq) |> fun e => ?_
            simpa [gate,here,prism_twice] using e
          rw [raw,gate_partner,gate_place,gate_place] at physical
          have otherEq : j.val=other := by
            apply (separate p j.val other j.property spec.1).mp
            cases b with | false => exact physical | true => exact physical.symm
          have e : j=o := Subtype.ext otherEq
          exact ⟨b,k,e ▸ raw⟩
  · rintro ⟨b,k,rfl⟩
    rw [gate_partner]
    exact gate_split p j b k

end MuThree.BinaryGeometry.PrismTree
