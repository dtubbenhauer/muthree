import MuThree.BinaryGeometryStars

/-! ## The selected-face condition in numbered edge coordinates

The actual first-return period is the denominator in Robert's level
formula. Every corner has either six or eight sides. Read its outgoing
arrows along the polygon-edge incidences on the boundary. Its level
is nonnegative precisely when the sum of these bits reaches the quota
in the numbered rail star.
-/

namespace MuThree.BinaryGeometry.Fitting
open BinaryRail MuThree.BinaryGeometry.Web MuThree.BinaryGeometry.Disk
open MuThree.BinaryGeometry.Cells MuThree.BinaryGeometry.Expansion MuThree.BinaryGeometry.Marked
open MuThree.BinaryGeometry.Selected MuThree.BinaryGeometry.Numbering MuThree.BinaryGeometry.Incidence
open MuThree.BinaryGeometry.Matching

def quota : FreeKey → Nat
  | .cap false 4 | .ear _ _ 0 | .bottom _ true => 2
  | _ => 1

def perimeterSize (p : Layout) (x : Exposed (binary p)) :=
  2*(if (binary p).glued ((binary p).prev x.val) then 3 else 2) +
    (if marks p x then 2 else 0)

private theorem period_free (p : Layout) (k : NamedFree p) :
    let x : Exposed (binary p) := ⟨freeSide p k,free_unglued p k⟩
    perimeterSize p x = 2*(quota k.val+2) := by
  obtain ⟨k,hk⟩ := k
  let f := freeLocation p k
  change 2*(if (owner p (prevAt p f).1 (prevAt p f).2).isSome then 3 else 2) +
    (if (match owner p (prevAt p f).1 (prevAt p f).2 with
          | none => true | some (.rung _,r) => !r | some (.ear _ _,r) => r)
      then 2 else 0) = 2*(quota k+2)
  cases k with
  | cap right k =>
    change k<5 at hk
    cases right <;> cases k with
    | zero => rfl
    | succ k =>
      have cases' : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
      rcases cases' with rfl|rfl|rfl|rfl <;> rfl
  | ear j a k =>
    cases k <;> rfl
  | top j k =>
    obtain ⟨hj,ha⟩ := hk
    cases k with
    | zero => rfl
    | succ k =>
      have ne : 2*(k+1)≠2*p.height j+3 := by omega
      have le : 2*(k+1)≤2*p.height j := by omega
      simp [f,freeLocation,prevAt,retreat,owner,quota, ne,le,show 2*(k+1)≠0 by omega]
  | topEnd j =>
    simp [f,freeLocation,prevAt,retreat,owner,quota]
  | bottom j r =>
    cases r <;> simp [f,freeLocation,prevAt,retreat,owner,quota,show ¬(2*p.height j+4≤2*p.height j) by omega]

def nameValid (p : Layout) : Name → Prop
  | .free k => validFree p k
  | .chord j => p.validJoin j

def keyOf (p : Layout) (n : Name) (h : nameValid p n) : Edge p :=
  match n with
  | .free k => .inl ⟨k,h⟩
  | .chord j => .inr ⟨j,h⟩

noncomputable def total (p : Layout) (a : Edge p → Bool) (n : Name) : Bool := by
  classical
  exact if h : nameValid p n then a (keyOf p n h) else false

theorem total_forget (p : Layout) (a : Edge p → Bool) (k : Edge p) :
    total p a (forget k)=a k := by
  classical
  cases k with
  | inl k => simp [total,forget,nameValid,keyOf,k.property]
  | inr j => simp [total,forget,nameValid,keyOf,j.property]

def outBit (A : Name → Bool) (e : Signed) := (twist e.2 (A e.1)).toNat

def outgoing (A : Name → Bool) (es : List Signed) := (es.map (outBit A)).sum

theorem read_actual_side (p : Layout) (φ : IncidenceOrientation p) (s : Side p) :
    twist (rawAddress p s.val).2 (total p (read p φ) (rawAddress p s.val).1) = φ.arrow s := by
  rw [numbered_address,total_forget]
  exact congrArg (fun η : IncidenceOrientation p => η.arrow s) (realize_read p φ)

def ActualLevels (p : Layout) (φ : IncidenceOrientation p) : Prop :=
  ∀ x : Exposed (binary p), perimeterSize p x ≤
    2*(2 + outgoing (total p (read p φ)) (actualSides p x))

def NumberedLevels (p : Layout) (a : Edge p → Bool) : Prop :=
  ∀ k : NamedFree p, quota k.val ≤ outgoing (total p a) (railStar p k.val)

theorem levels_in_coordinates (p : Layout) (φ : IncidenceOrientation p) :
    ActualLevels p φ ↔ NumberedLevels p (read p φ) := by
  have atKey (k : NamedFree p) :
      let x : Exposed (binary p) := ⟨freeSide p k,free_unglued p k⟩
      actualSides p x=railStar p k.val := by
    obtain ⟨x,hx,e⟩ := at_exposed_key p k
    have heq : x = ⟨freeSide p k,free_unglued p k⟩ := Subtype.ext hx
    rw [heq,geometry_stars p k.val k.property] at e
    exact e
  constructor
  · intro all k
    let x : Exposed (binary p) := ⟨freeSide p k,free_unglued p k⟩
    have h := all x
    have edges : actualSides p x=railStar p k.val := atKey k
    have len : perimeterSize p x = 2*(quota k.val+2) := period_free p k
    rw [edges,len] at h
    omega
  · intro all x
    obtain ⟨k,h⟩ := free_complete p x
    have heq : x=⟨freeSide p k,free_unglued p k⟩ := Subtype.ext (Subtype.ext h.symm)
    obtain rfl := heq
    rw [atKey k,period_free p k]
    have h := all k
    omega

/-- Simultaneous geometric statement for all words: an orientation in the
original incidences is reconstructed from its numbered arrows, those arrows
test the real selected-face levels, and every surviving boundary end has its
unique partner at the same corner. -/
theorem sewn_orientation_and_matching (word : List Move) :
    let p := ofWord word
    (∀ φ : IncidenceOrientation p, realize p (read p φ)=φ ∧
      (ActualLevels p φ ↔ NumberedLevels p (read p φ))) ∧
    (∀ a : Edge p → Bool, read p (realize p a)=a) ∧
    (∀ l k : Leg p, (l.1=k.1 ∧ l≠k) ↔ k=matching l) :=
  ⟨fun φ => ⟨realize_read _ φ,levels_in_coordinates _ φ⟩,read_realize _,forced_reduced_matching⟩

end MuThree.BinaryGeometry.Fitting
