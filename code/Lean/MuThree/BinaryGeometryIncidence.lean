import MuThree.BinaryGeometryNumbering

/-! ## Incidence signs at the actual selected faces

The corner at an exposed dart x is its initial vertex. Its two exterior
edges are x and the next exposed side in the reversed rim walk. If the
preceding inside side is glued, that chord is its third edge. This file
reads all of these sides in the numbers of BinaryGeometryNumbering.
-/
namespace MuThree.BinaryGeometry.Incidence

open MuThree.BinaryGeometry.Cells MuThree.BinaryGeometry.Disk
open MuThree.BinaryGeometry.Numbering MuThree.BinaryGeometry.Selected

inductive Name where
  | free (key : FreeKey)
  | chord (key : Join)
  deriving DecidableEq,Repr

abbrev Signed := Name × Bool

def rawAddress (p : Layout) (s : Face × Nat) : Signed :=
  match owner p s.1 s.2 with
  | some (j,b) => (.chord j,b)
  | none => (.free (freeName p s.1 s.2),reversedFree (freeName p s.1 s.2))

def forget : Edge p → Name
  | .inl k => .free k.val
  | .inr j => .chord j.val

theorem numbered_address (p : Layout) (s : Side p) :
    rawAddress p s.val = (forget (address p s).1,(address p s).2) := by
  unfold address
  split <;> rename_i h <;> simp [rawAddress,h,forget]

theorem free_address (p : Layout) (k : FreeKey) (hk : validFree p k) :
    rawAddress p (freeLocation p k)=(.free k,reversedFree k) := by
  have eq := numbered_address p (freeSide p ⟨k,hk⟩)
  simpa only [address_free,forget] using eq

theorem chord_address (p : Layout) (j : Join) (b : Bool) (hj : p.validJoin j) :
    rawAddress p (locate p j b)=(.chord j,b) := by
  have eq := numbered_address p (joinSide p ⟨j,hj⟩ b)
  simpa only [address_join,forget] using eq

def prevAt (p : Layout) (s : Face×Nat) : Face×Nat :=
  (s.1,retreat (p.size s.1) s.2)

def invert (e : Signed) : Signed := (e.1,!e.2)

def sidesAt (p : Layout) (x : FreeKey) : List Signed :=
  let a := freeLocation p x
  let b := prevAt p a
  let first : Signed := (.free x,reversedFree x)
  match owner p b.1 b.2 with
  | none => [first,invert (rawAddress p b)]
  | some (j,bank) => [first,(.chord j,!bank),invert (rawAddress p (prevAt p (locate p j (!bank))))]

/-- This is the incidence list of red edges on the original cell corners,
before the orientation values are introduced. The third entry is present
exactly at an endpoint of a shared side. -/
def actualSides (p : Layout) (x : Exposed (binary p)) : List Signed :=
  let c := binary p
  let prevSide := c.prev x.val
  let first := rawAddress p x.val.val
  let last := invert (rawAddress p (c.rimNext x).val.val)
  if c.glued prevSide then [first,invert (rawAddress p prevSide.val),last] else [first,last]

theorem at_exposed_key (p : Layout) (k : NamedFree p) :
    ∃ x : Exposed (binary p), x.val=freeSide p k ∧ actualSides p x=sidesAt p k.val := by
  have h := free_unglued p k
  refine ⟨⟨freeSide p k,h⟩,rfl,?_⟩
  let a := freeLocation p k.val
  let b := prevAt p a
  have hh := free_address p k.val k.property
  cases code : owner p b.1 b.2 with
  | none =>
    change _=sidesAt p k.val
    have notG : (binary p).glued ((binary p).prev (freeSide p k))=false := by
      change (owner p b.1 b.2).isSome=false
      simp [code]
    simp only [actualSides,notG,Bool.false_eq_true,if_false,Disk.Cells.rimNext,
      dite_false,sidesAt]
    change [rawAddress p a,invert (rawAddress p b)]=_
    dsimp [b,a] at code
    simp [a,b,hh,code]
  | some jb =>
    obtain ⟨j,bank⟩ := jb
    have g : (binary p).glued ((binary p).prev (freeSide p k))=true := by
      change (owner p b.1 b.2).isSome=true
      simp [code]
    have addr : rawAddress p b = (.chord j,bank) := by simp [rawAddress,code]
    let s := (binary p).prev (freeSide p k)
    have flip : ((binary p).mate s).val=locate p j (!bank) := by
      change (mate p s).val=_
      have hs : owner p s.val.1 s.val.2=some (j,bank) := code
      unfold mate
      split <;> simp_all <;> grind
    simp only [actualSides,g,if_true,Disk.Cells.rimNext,dite_true,sidesAt]
    change [rawAddress p a,invert (rawAddress p b),invert (rawAddress p (prevAt p ((binary p).mate s).val))]=_
    rw [flip,addr]
    dsimp [b,a] at code
    simp [code,invert,hh,a]


end MuThree.BinaryGeometry.Incidence
