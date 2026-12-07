import MuThree.BinaryGeometryReconstruction

/-! Every field read by the rail calculation is an edge of the sewn web.
Consequently two possible extensions of an arrow function to unused names
produce the same assignment, and equality of the read assignment forces
agreement on every web edge. -/
namespace MuThree.BinaryGeometry.Coordinates
open BinaryRail MuThree.BinaryGeometry.Cells MuThree.BinaryGeometry.Numbering
open MuThree.BinaryGeometry.Incidence MuThree.BinaryGeometry.Fitting
open MuThree.BinaryGeometry.Schedule MuThree.BinaryGeometry.Pieces MuThree.BinaryGeometry.Traversal
open MuThree.BinaryGeometry.Fields MuThree.BinaryGeometry.Reconstruction

def Agrees (p : Layout) (a b : Arrows) := ∀ n, nameValid p n → a n=b n

theorem total_agrees (p : Layout) (a : Arrows) : Agrees p (total p (fun e => a (forget e))) a := by
  intro n hn
  cases n <;> simp [total,hn,keyOf,forget]

theorem free_eq {p : Layout} {a b : Arrows} (agree : Agrees p a b) (k : FreeKey) (v : validFree p k) :
    a (.free k)=b (.free k) := agree _ v

theorem chord_eq {p : Layout} {a b : Arrows} (agree : Agrees p a b) (k : Join) (v : p.validJoin k) :
    a (.chord k)=b (.chord k) := agree _ v

private theorem code_eq {p : Layout} {a b : Arrows} (agree : Agrees p a b) (ns : List Name)
    (all : ∀ n∈ns, nameValid p n) : code a ns=code b ns :=
  congrArg pack (List.map_congr_left fun n hn => agree n (all n hn))

theorem port_eq {p : Layout} {a b : Arrows} (agree : Agrees p a b) (j k : Nat)
    (hj : j<p.gaps) (hk : k≤p.height j) : port a j k=port b j k := by
  simp [port,free_eq agree (.top j k) ⟨hj,hk⟩,free_eq agree (.bottom j false) hj]

theorem cap_eq {p : Layout} {a b : Arrows} (agree : Agrees p a b) (r : Bool) :
    code a (capNames p r)=code b (capNames p r) := by
  apply code_eq agree
  intro n hn
  simp [capNames] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl <;> cases r <;> simp [nameValid,Layout.validJoin,validFree]

theorem records_agree {p : Layout} {a b : Arrows} (agree : Agrees p a b) :
    (record p a).left=(record p b).left ∧ (record p a).right=(record p b).right ∧
      ∀ t, validTag p t → (record p a).atTag t=(record p b).atTag t := by
  have pos := p.nonempty
  refine ⟨Field.ext (port_eq agree 0 0 pos (Nat.zero_le _)) (cap_eq agree false),?_,?_⟩
  · apply Field.ext _ (cap_eq agree true)
    simp [record,lastPort,free_eq agree (.topEnd (p.gaps-1)) (by change p.gaps-1<p.gaps; omega),
      free_eq agree (.bottom (p.gaps-1) true) (by change p.gaps-1<p.gaps; omega)]
  · intro t v
    apply Field.ext
    · cases t with
      | A j i => exact port_eq agree j (i+1) v.1 v.2
      | D j => exact port_eq agree (j+1) 0 v (Nat.zero_le _)
    · apply code_eq agree
      intro n hn
      cases t with
      | A j t =>
        obtain ⟨hj,ht⟩ := v
        simp [innerNames] at hn
        rcases hn with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [nameValid,Layout.validJoin,validFree,hj,ht]
      | D j =>
        change j+1<p.gaps at v
        simp [innerNames] at hn
        rcases hn with rfl|rfl|rfl <;> simp [nameValid,Layout.validJoin,validFree] <;> omega

theorem write_congr (p : Layout) (d e : Records) (left : d.left=e.left) (right : d.right=e.right)
    (phase : ∀ t, validTag p t → d.atTag t=e.atTag t) : Agrees p (write p d) (write p e) := by
  intro n hn
  have opening_eq (j : Nat) (hj : j<p.gaps) : opening d j=opening e j := by
    cases j with | zero => simp [opening,left] | succ j => simp [opening,phase (.D j) hj]
  cases n with
  | free k =>
    cases k with
    | cap b k => cases b <;> simp [write,left,right]
    | ear j t k => simp [write,phase (.A j t) ⟨hn.1,hn.2.1⟩]
    | top j k =>
      obtain ⟨hj,hk⟩ := hn
      cases k with
      | zero => simp [write,opening_eq j hj]
      | succ k => simp [write,phase (.A j k) ⟨hj,hk⟩]
    | topEnd j =>
      change j<p.gaps at hn
      by_cases last : j+1=p.gaps
      · simp [write,last,right]
      · simp [write,last,phase (.D j) (by change j+1<p.gaps; omega)]
    | bottom j b =>
      change j<p.gaps at hn
      cases b with
      | false => simp [write,opening_eq j hn]
      | true =>
        by_cases last : j+1=p.gaps
        · simp [write,last,right]
        · simp [write,last,phase (.D j) (by change j+1<p.gaps; omega)]
  | chord j =>
    cases j with
    | ear j t => simp [write,phase (.A j t) hn]
    | rung j =>
      change j≤p.gaps at hn
      cases j with
      | zero => simp [write,left]
      | succ j =>
        by_cases last : j+1=p.gaps
        · simp [write,last,right]
        · simp [write,last,phase (.D j) (by change j+1<p.gaps; omega)]

end MuThree.BinaryGeometry.Coordinates
