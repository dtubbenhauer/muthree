import MuThree.BinaryGeometrySchedule
import MuThree.BinaryGeometryLevels

/-! Local rail tests on the polygon-cell numbering. Each step's two port
values are read from named edges of the same dissection. The list of bits
inside each piece is in the order used by the binary transfer calculation. -/
namespace MuThree.BinaryGeometry.Pieces
open BinaryRail MuThree.BinaryGeometry.Cells MuThree.BinaryGeometry.Numbering
open MuThree.BinaryGeometry.Incidence MuThree.BinaryGeometry.Fitting MuThree.BinaryGeometry.Schedule

abbrev Arrows := Name → Bool

def pack : List Bool → Nat
  | [] => 0
  | b::bs => b.toNat + 2*pack bs

theorem pack_bound (bs : List Bool) : pack bs < 2^bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih => simp only [pack,List.length_cons,Nat.pow_succ]; cases b <;> simp at * <;> omega

@[simp] theorem bit_head (b : Bool) (bs : List Bool) : (pack (b::bs)).testBit 0=b := by
  cases b <;> simp [pack,Nat.testBit_eq_decide_div_mod_eq]

@[simp] theorem bit_tail (b : Bool) (bs : List Bool) (i : Nat) :
    (pack (b::bs)).testBit (i+1)=(pack bs).testBit i := by
  rw [Nat.testBit_succ,pack]
  congr 1
  cases b <;> simp <;> omega

def port (a : Arrows) (j k : Nat) : Ports := ⟨a (.free (.top j k)),a (.free (.bottom j false))⟩

def lastPort (p : Layout) (a : Arrows) : Ports :=
  ⟨a (.free (.topEnd (p.gaps-1))),a (.free (.bottom (p.gaps-1) true))⟩

def capNames (p : Layout) (r : Bool) : List Name :=
  [.chord (.rung (if r then p.gaps else 0)),.free (.cap r 0),.free (.cap r 1),.free (.cap r 2),.free (.cap r 3),.free (.cap r 4)]

def innerNames : Tag → List Name
  | .A j t => [.chord (.ear j t),.free (.ear j t 0),.free (.ear j t 1),.free (.ear j t 2),.free (.ear j t 3),.free (.ear j t 4)]
  | .D j => [.free (.topEnd j),.free (.bottom j true),.chord (.rung (j+1))]

def code (a : Arrows) (ns : List Name) := pack (ns.map a)

def before (p : Layout) (a : Arrows) : Tag → Ports
  | .A j t => port a j t
  | .D j => port a j (p.height j)

def after (a : Arrows) : Tag → Ports
  | .A j t => port a j (t+1)
  | .D j => port a (j+1) 0

def atKey (p : Layout) (a : Arrows) (k : FreeKey) := quota k ≤ Fitting.outgoing a (railStar p k)

def leftKeys : List FreeKey := [.top 0 0,.cap false 4,.cap false 0,.cap false 1,.cap false 2,.cap false 3]

def rightKeys (p : Layout) : List FreeKey :=
  [.cap true 0,.bottom (p.gaps-1) true,.cap true 1,.cap true 2,.cap true 3,.cap true 4]

def lastKeys (p : Layout) : List FreeKey := [.topEnd (p.gaps-1),.bottom (p.gaps-1) false]

def innerKeys : Tag → List FreeKey
  | .A j t => [.ear j t 0,.top j (t+1),.ear j t 1,.ear j t 2,.ear j t 3,.ear j t 4]
  | .D j => [.topEnd j,.bottom j false,.top (j+1) 0,.bottom j true]

local syntax "local_stars" : tactic
macro_rules | `(tactic| local_stars) => `(tactic|
  (simp [atKey,quota,Fitting.outgoing,railStar,outBit,twist,
    leftKeys,rightKeys,lastKeys,innerKeys,nonnegative,MuThree.BinaryGeometry.outgoing,
    capStars,moveStars,pathStars,lastStars,code,capNames,innerNames,port,before,after,
    lastPort,Ports.flip,-Nat.testBit_zero] <;> omega))

theorem left_stars (p : Layout) (a : Arrows) :
    (∀ k∈leftKeys, atKey p a k) ↔ nonnegative (capStars (port a 0 0) (code a (capNames p false))) := by
  local_stars

theorem right_stars (p : Layout) (a : Arrows) :
    (∀ k∈rightKeys p, atKey p a k) ↔ nonnegative (capStars (lastPort p a).flip (code a (capNames p true))) := by
  have h : p.gaps-1+1=p.gaps := by have := p.nonempty; omega
  simp only [rightKeys, List.forall_mem_cons]
  unfold atKey
  simp only [railStar,h,if_true]
  local_stars

theorem last_stars (p : Layout) (a : Arrows) :
    (∀ k∈lastKeys p, atKey p a k) ↔ nonnegative
      (lastStars (port a (p.gaps-1) (p.height (p.gaps-1))) (lastPort p a)) := by
  local_stars

theorem inner_stars (p : Layout) (a : Arrows) (t : Tag) (v : validTag p t) :
    (∀ k∈innerKeys t, atKey p a k) ↔ nonnegative
      (moveStars t.move (before p a t) (after a t) (code a (innerNames t))) := by
  cases t with
  | A j t => change (_ ↔ nonnegative (moveStars .A _ _ _)); local_stars
  | D j =>
    change j+1<p.gaps at v
    change (_ ↔ nonnegative (moveStars .D _ _ _))
    simp only [innerKeys,List.forall_mem_cons]
    unfold atKey
    simp only [railStar,if_neg (by omega : j+1≠p.gaps),Nat.add_one_sub_one]
    local_stars

/-- The cap, insertion, and subdivision lists together test every exposed corner. -/
theorem cover (p : Layout) (f : FreeKey → Prop) :
    (∀ k, validFree p k → f k) ↔ (∀ k∈leftKeys, f k) ∧ (∀ k∈rightKeys p, f k) ∧
      (∀ k∈lastKeys p, f k) ∧ ∀ t, validTag p t → ∀ k∈innerKeys t, f k := by
  have pos := p.nonempty
  constructor
  · intro all
    refine ⟨?_,?_,?_,?_⟩
    · intro k mem; simp [leftKeys] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> apply all <;> simp [validFree,pos]
    · intro k mem; simp [rightKeys] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> apply all <;> simp [validFree] <;> omega
    · intro k mem; simp [lastKeys] at mem
      rcases mem with rfl|rfl <;> apply all <;> change p.gaps-1<p.gaps <;> omega
    · intro t v k mem
      cases t with
      | A j t =>
        obtain ⟨hj,ht⟩ := v
        simp [innerKeys] at mem
        rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> apply all <;> simp [validFree,hj,ht] <;> omega
      | D j =>
        change j+1<p.gaps at v
        simp [innerKeys] at mem
        rcases mem with rfl|rfl|rfl|rfl <;> apply all <;> simp [validFree] <;> omega
  · rintro ⟨left,right,last,inner⟩ k v
    cases k with
    | cap r k =>
      change k<5 at v
      have cases' : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
      cases r <;> rcases cases' with rfl|rfl|rfl|rfl|rfl <;>
        first | exact left _ (by decide) | exact right _ (by simp [rightKeys])
    | ear j t k =>
      obtain ⟨hj,ht,hk⟩ := v
      apply inner (.A j t) ⟨hj,ht⟩
      simp [innerKeys]; omega
    | top j k =>
      obtain ⟨hj,hk⟩ := v
      cases k with
      | succ k => exact inner (.A j k) ⟨hj,by omega⟩ _ (by simp [innerKeys])
      | zero =>
        cases j with
        | zero => exact left _ (by decide)
        | succ j => exact inner (.D j) hj _ (by simp [innerKeys])
    | topEnd j =>
      change j<p.gaps at v
      by_cases h : j=p.gaps-1
      · exact last _ (by simp [lastKeys,h])
      · exact inner (.D j) (by change j+1<p.gaps; omega) _ (by simp [innerKeys])
    | bottom j r =>
      change j<p.gaps at v
      by_cases h : j=p.gaps-1
      · cases r with
        | false => exact last _ (by simp [lastKeys,h])
        | true => exact right _ (by simp [rightKeys,h])
      · apply inner (.D j) (by change j+1<p.gaps; omega)
        cases r <;> simp [innerKeys]

end MuThree.BinaryGeometry.Pieces
