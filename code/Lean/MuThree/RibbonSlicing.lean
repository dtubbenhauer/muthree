import WebReduction.Graph

/-! A linear cut of a closed trivalent ribbon drawing. The receiving
half of each cut is a transparent extension of the strand in the slab
to its left. No component can consist entirely of suppressed cut ports:
following any receiving port exits at a genuine vertex in finitely many
steps. The two tracing lemmas retain the actual mate array at every step. -/
namespace MuThree.RibbonSlicing
open Double.Diagram

structure Slab (L : Type) where
  west : Nat
  east : Nat
  graph : Graph
  name : Nat→L

abbrev Slab.bound (s : Slab L) := s.west+s.east

def seam (s t : Slab L) := s.east=t.west ∧ ∀ i, i<s.east → s.name (s.west+i)=t.name i

def suffixSeams (s : Slab L) : List (Slab L)→Prop
  | [] => s.east=0
  | t::ts => seam s t ∧ suffixSeams t ts

def ClosedSeams : List (Slab L)→Prop
  | [] => True
  | s::ss => s.west=0 ∧ suffixSeams s ss

structure Local (s : Slab L) (peer : L→L→Prop) : Prop where
  bounds : s.bound≤s.graph.size
  mate_lt (i : Fin s.graph.size) : mate s.graph i<s.graph.size
  invol (i : Fin s.graph.size) : mate s.graph (mate s.graph i)=i.val
  west (i : Nat) (h : i<s.west) : s.west≤mate s.graph i
  east (i : Nat) (h : i<s.east) : let j:=mate s.graph (s.west+i); j<s.west ∨ s.bound≤j
  bond (i : Fin s.graph.size) : let j:=mate s.graph i
    if i.val<s.west ∨ j<s.west then s.name i=s.name j else peer (s.name i) (s.name j)

/-- The complete trail beginning at a west port, with the local mate and
ordered seam on each continuation. Each recursive step consumes a slab. -/
inductive Forward : (slabs : List (Slab L))→Nat→(Slab L)→Nat→Prop
  | endAt {s i ss} (body : s.bound≤mate s.graph i) : Forward (s::ss) i s (mate s.graph i)
  | across {s t i j ss u k} (atPort : mate s.graph i=s.west+j) (out : j<s.east)
      (next : Forward (t::ss) j u k) : Forward (s::t::ss) i u k

/-- The first local strand in every step in this direction touches its
west port. Its label agrees through the entire contracted path. -/
theorem forward_endpoint {L : Type} (peer : L→L→Prop) (s : Slab L) (ss : List (Slab L))
    (localLaw : ∀ t∈s::ss, Local t peer) (j : Nat) (west : j<s.west)
    (seams : suffixSeams s ss) : ∃ t k, Forward (s::ss) j t k ∧ t∈s::ss ∧
      t.bound≤k ∧ k<t.graph.size ∧ s.name j=t.name k := by
  induction ss generalizing s j with
  | nil =>
    have h := localLaw s (by simp)
    have k := h.west j west
    have fin : j<s.graph.size := by have bound := h.bounds; unfold Slab.bound at bound; omega
    have equal := h.bond ⟨j,fin⟩
    simp only [west,true_or,if_true] at equal
    change s.east=0 at seams
    have inside : s.bound≤mate s.graph j := by unfold Slab.bound; omega
    exact ⟨s,_,.endAt inside,by simp,inside,h.mate_lt ⟨j,fin⟩,equal⟩
  | cons v vs ih =>
    have h := localLaw s (by simp)
    have fin : j<s.graph.size := by have bound := h.bounds; unfold Slab.bound at bound; omega
    let k := mate s.graph j
    have equal : s.name j=s.name k := by simpa only [west,true_or,if_true] using h.bond ⟨j,fin⟩
    by_cases inside : s.bound≤k
    · exact ⟨s,k,.endAt inside,by simp,inside,h.mate_lt ⟨j,fin⟩,equal⟩
    · have after : s.west≤k := h.west j west
      let i := k-s.west
      have loc : k=s.west+i := by dsimp [i]; omega
      have port : i<s.east := by unfold Slab.bound at inside; omega
      obtain ⟨next,tail⟩ := seams
      obtain ⟨t,b,tr,mem,bnd,sz,val⟩ := ih v (fun t ht=>localLaw t (.tail _ ht)) i (next.1 ▸ port) tail
      exact ⟨t,b,.across loc port tr,.tail _ mem,bnd,sz,equal.trans ((congrArg s.name loc).trans ((next.2 _ port).trans val))⟩

/-- The distributed definition of a closed ribbon graph. Interior
addresses are globally bijective, incidences are checked on every local
mate, and adjacent ordered cuts agree pointwise. `forward_endpoint`
excludes additional free circles on the erased seams. -/
structure Cut {D L : Type} (edge cycle : D→D) (id : D→L) (slabs : List (Slab L)) : Prop where
  injective : ∀ {x y}, id x=id y → x=y
  interior : ∀ d, ∃ pre s post i, slabs=pre++s::post ∧ s.bound≤i ∧ i<s.graph.size ∧ s.name i=id d
  unique : ∀ pre s post i pre' t post' j, slabs=pre++s::post → slabs=pre'++t::post' →
    s.bound≤i → i<s.graph.size → t.bound≤j → j<t.graph.size → s.name i=t.name j → pre.length=pre'.length ∧ i=j
  onto : ∀ s∈slabs, ∀ i, s.bound≤i → i<s.graph.size → ∃ d, id d=s.name i
  localLaw : ∀ s∈slabs, Local s (fun a b=>∃ d, id d=a ∧ id (edge d)=b)
  rotation : ∀ s∈slabs, ∀ i, s.bound≤i → i<s.graph.size → ∀ d, id d=s.name i → id (cycle d)=s.name (rot s.bound i)
  seams : ClosedSeams slabs

end MuThree.RibbonSlicing
