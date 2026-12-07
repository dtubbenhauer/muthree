import MuThree.SmallWebs

/-! The small cases of Lemma CD.1, p. 44, lines 3421–3423.
Use the actual one- and two-flower boundary graphs. Each interior set of
three darts is reversed on the reflected sheet. At each of the b legs
the two incident trivalent darts are joined without a boundary vertex. -/
namespace MuThree.SmallWebs.Doubles
open MuThree.Double.Diagram

def reflectSlot (i : Nat) := 3*(i/3)+(2-i%3)
def slot (b : Bool) (i : Nat) := if b then reflectSlot i else i

theorem reflect_twice (i : Nat) : reflectSlot (reflectSlot i)=i := by unfold reflectSlot; omega
theorem reverses_rotation (i : Nat) :
    reflectSlot (rot 0 i)=rot 0 (rot 0 (reflectSlot i)) := by
  unfold reflectSlot rot
  simp only [Nat.not_lt_zero,if_false,Nat.zero_add,Nat.sub_zero]
  omega

def graph (w : Web) : Graph := Id.run do
  let n := w.g.size-w.b
  return Array.ofFn (n:=2*n) fun d =>
    let reflected := decide (n≤d.val)
    let original := slot reflected (d.val%n)
    let target := mate w.g (w.b+original)
    if target<w.b then
      (!reflected).toNat*n+slot (!reflected) (mate w.g target-w.b)
    else reflected.toNat*n+slot reflected (target-w.b)

def correctTop (w : Web) : Bool := match bracket 0 (graph w) with
  | none => false
  | some t => t.getD (0,w.b) 0==2 &&
    t.toList.all (fun ((i,d),_) => i==0 && decide (d≤(w.b:Int)))

set_option maxRecDepth 10000 in
theorem small : correctTop flower=true ∧ correctTop theta=true := by native_decide

theorem degree {w : Web} (h : correctTop w=true) :
    ∃ t, bracket 0 (graph w)=some t ∧ t.getD (0,w.b) 0=2 ∧
      ∀ d : Int, (w.b:Int)<d → t.getD (0,d) 0=0 := by
  cases eq : bracket 0 (graph w) with
  | none => simp [correctTop,eq] at h
  | some t =>
    simp [correctTop,eq] at h
    refine ⟨t,rfl,h.1,?_⟩
    intro d hi
    by_cases mem : (0,d)∈t
    · obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp ((Std.HashMap.mem_iff_isSome_getElem?).mp mem)
      have bound := (h.2 _ _ _ hv).2
      omega
    · simp [Std.HashMap.getD_eq_fallback mem]

theorem flower_and_theta :
    (∃ t, bracket 0 (graph flower)=some t ∧ t.getD (0,12) 0=2 ∧ ∀ d : Int, 12<d → t.getD (0,d) 0=0) ∧
    (∃ t, bracket 0 (graph theta)=some t ∧ t.getD (0,18) 0=2 ∧ ∀ d : Int, 18<d → t.getD (0,d) 0=0) :=
  ⟨degree small.1,degree small.2⟩

end MuThree.SmallWebs.Doubles
