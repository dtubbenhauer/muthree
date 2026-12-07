import Applications.HoneycombPhysical

/-! Physical colorings after simultaneous flower retractions in §5A.
A retracted disk loses its 24 trivalent vertices and 30 interior edges.
Its remaining twelve legs are joined in the six pairs of the actual
flower matching. A color on an arc is the common color of its two legs.
We use one ambient edge-coordinate system for all diagrams: coordinates
on deleted edges are fixed to the periodic value and carry no choices. -/
noncomputable section
namespace MuThree.Application.ReducedHoneycomb
open Honeycomb Honeycomb.Patches DeformedFlower

variable {L : ℕ}
instance retainedPositions (U : Finset (Hex L)) : Positioned U where
  ij a := Positioned.ij a.val
  distinguish h := Subtype.ext (Positioned.distinguish h)

def deletedCorner (U : Finset (Hex L)) (t : Tri) : Prop :=
  ∃ a : Hex L, a ∉ U ∧ ∃ v : Corner, t = placedCorner a v

def legAt (a : Hex L) (i : Fin 6) (side : Bool) : Edge :=
  shift (origin a) (terminal (i,side))

def boundaryEdge (L : ℕ) (e : Edge) : Prop :=
  ¬used L e ∨ (¬inDisk L (endpoints e).1 ∧ ¬inDisk L (endpoints e).2)

structure Laws (L : ℕ) (b : Bool) (U : Finset (Hex L)) (f : Edge → Color) : Prop where
  vertices (t) : OnDisk L t → ¬deletedCorner U t → legal f t
  boundary (e) : boundaryEdge L e → f e = periodic e
  deleted (a : Hex L) (ha : a ∉ U) (s : Site) : f (placed a s) = periodic (placed a s)
  arcs (a : Hex L) (ha : a ∉ U) (i : Fin 6) : f (legAt a i false) = f (legAt a i true)
  fork (hf : b=true) (p : NegativePort L) :
    let cs := branch (periodic (legEdge L p))
    distinct3 (f (legEdge L p)) cs.1 cs.2=true

def Whole (L : ℕ) (b : Bool) (U : Finset (Hex L)) := {f : Edge → Color // Laws L b U f}

def color {b : Bool} {U : Finset (Hex L)} (x : Whole L b U) : Edge → Color := x.val

theorem color_injective {b : Bool} {U : Finset (Hex L)} :
    Function.Injective (@color L b U) := fun _ _ h => Subtype.ext h

private def edgeCode (L : ℕ) {b : Bool} {U : Finset (Hex L)} (x : Whole L b U)
    (v : Disk.Site L) (d : Fin 3) : Color := color x (slot ⟨v.val.down,v.val.u,v.val.v⟩ d)

instance (L : ℕ) (b : Bool) (U : Finset (Hex L)) : Fintype (Whole L b U) := by
  classical
  apply Fintype.ofInjective (edgeCode L)
  intro x y eqn
  apply Subtype.ext
  funext e
  by_cases hit : used L e
  · obtain ⟨t,d,ht,rfl⟩ := hit
    exact congrFun (congrFun eqn ⟨triVertex t,ht⟩) d
  · exact (x.property.boundary _ (Or.inl hit)).trans (y.property.boundary _ (Or.inl hit)).symm

instance (L : ℕ) (b : Bool) (U : Finset (Hex L)) : DecidableEq (Whole L b U) :=
  Classical.decEq _

/-- The only color that the two physical legs permit on each new arc.
The pairing is the original integral flower's boundary matching. -/
theorem six_arcs {b : Bool} {U : Finset (Hex L)} (x : Whole L b U)
    (a : Hex L) (ha : a ∉ U) :
    ∃! cs : Fin 6 → Color, ∀ i side,
      SmallWebs.matching SmallWebs.flower (FlowerIso.raw (FlowerIso.leg (i,side))) =
        FlowerIso.raw (FlowerIso.leg (i,!side)) ∧
      cs i = color x (legAt a i side) := by
  refine ⟨fun i => color x (legAt a i false), ?_, ?_⟩
  · intro i side
    exact ⟨(physical_matching a i side).1,by cases side <;> first | rfl | exact x.property.arcs a ha i⟩
  · intro cs h; exact funext (fun i => (h i false).2)

private theorem terminal_out (a : Hex L) (i : Fin 6) (s : Bool) :
    ¬Inside (Hex L) (legAt a i s) := by
  cases s
  · exact outward a (i,2) 2 (i,false) (by simp [entry])
  · exact outward a (i,3) 2 (i,true) (by simp [entry])

private theorem project_site {U : Finset (Hex L)} {e : Edge} :
    Inside U e → Inside (Hex L) e := by
  rintro ⟨⟨a,s⟩,eqn⟩
  exact ⟨(a.val,s),eqn⟩

private theorem removed_out (U : Finset (Hex L)) {a : Hex L} (ha : a ∉ U) (s : Site) :
    ¬Inside U (placed a s) := by
  rintro ⟨⟨j,t⟩,he⟩
  have h := (placed_unique (show placed j.val t = placed a s from he)).1
  exact ha (h ▸ j.property)

private theorem boundary_out {e : Edge} (h : boundaryEdge L e) : ¬Inside (Hex L) e := by
  rintro ⟨⟨g,s⟩,rfl⟩
  rcases h with out | fringe
  · exact out (hex_edge_used L g s)
  · exact fringe.1 (patch_site_inner L g s)

private def intoWhole (b : Bool) (U : Finset (Hex L)) (f : Fiber U L) : Whole L b U :=
  ⟨f.val,{
    vertices := fun t ht _ => f.property.1 t ht
    boundary := fun e h => f.property.2 e (fun hin => boundary_out h (project_site hin))
    deleted := fun a ha s => f.property.2 _ (removed_out U ha s)
    arcs := fun a _ i => by
      rw [f.property.2 _ (fun hin => terminal_out a i false (project_site hin)),
        f.property.2 _ (fun hin => terminal_out a i true (project_site hin))]
      exact (physical_matching a i false).2
    fork := fun _ p => by
      rw [f.property.2 _ (fun hin => fork_external L p (project_site hin))]
      exact (show ∀c : Color, distinct3 c (branch c).1 (branch c).2=true by decide) _ }⟩

def embed (L : ℕ) (b : Bool) (U : Finset (Hex L)) : Packing.States U ↪ Whole L b U where
  toFun q := intoWhole b U (glue q)
  inj' := by
    intro q r eqn
    have h : (glue q : Fiber U L) = glue r := Subtype.ext (congrArg color eqn)
    have hl (a : U) (v : Corner) : OnDisk L (placedCorner a v) := hex_on_disk L a.val v
    exact (cut_glue hl q).symm.trans ((congrArg (cut hl) h).trans (cut_glue hl r))

theorem fixed_iff {b : Bool} {U : Finset (Hex L)} (x : Whole L b U) :
    x ∈ Set.range (embed L b U) ↔ ∀ e, ¬ Inside (Hex L) e → color x e = periodic e := by
  constructor
  · rintro ⟨q,rfl⟩ e out
    exact (glue q : Fiber U L).property.2 _ (fun h => out (project_site h))
  · intro fixed
    have off (e : Edge) (h : ¬Inside U e) : color x e = periodic e := by
      by_cases h' : Inside (Hex L) e
      · obtain ⟨⟨a,s⟩,rfl⟩ := h'
        apply x.property.deleted
        exact fun ha => h ⟨(⟨a,ha⟩,s),rfl⟩
      · exact fixed e h'
    have vertices (t : Tri) (ht : OnDisk L t) : legal (color x) t := by
      by_cases removed : deletedCorner U t
      · obtain ⟨a,ha,v,hv⟩ := removed
        have atVertex (d : Fin 3) : color x (slot t d) = periodic (slot t d) := by
          apply off
          rintro ⟨⟨j,s⟩,h⟩
          obtain ⟨w,hw⟩ := touches_corner t d j.val s h.symm
          exact ha (corners_separate (hw.symm.trans hv) ▸ j.property)
        intro i j ne
        rw [atVertex,atVertex]
        exact periodic_legal t i j ne
      · exact x.property.vertices t ht removed
    let f : Fiber U L := ⟨color x,vertices,off⟩
    have hl (a : U) (v : Corner) : OnDisk L (placedCorner a v) := hex_on_disk L a.val v
    refine ⟨cut hl f,?_⟩
    apply color_injective
    change (glue (cut hl f) : Fiber U L).val = f.val
    exact congrArg Subtype.val (glue_cut hl f)

/-- A remaining trivalent vertex has none of the thirty internal edges
of any removed flower. Its three original darts therefore give its three
actual pigments in the cut-away graph. -/
theorem retained_incidence (U : Finset (Hex L)) {t : Tri} (ht : ¬deletedCorner U t)
    {a : Hex L} (ha : a ∉ U) (s : Site) (d : Fin 3) : slot t d ≠ placed a s := by
  intro equality
  exact ht ⟨a,ha,touches_corner t d a s equality⟩

/-- Every shifted flower has 24 different vertices and 30 different
internal edges. Its 12 terminal legs are distinct and disjoint from
the interiors of every disk in the packing. -/
theorem drawing (a : Hex L) :
    Function.Injective (placedCorner a) ∧ Function.Injective (placed a) ∧
    Function.Injective (fun p : Terminal => legAt a p.1 p.2) ∧
    ∀p : Terminal, ¬Inside (Hex L) (legAt a p.1 p.2) := by
  have shift_inj (z : Axial) : Function.Injective (shift z) := by
    intro u v eqn
    obtain ⟨i,x,y⟩ := u
    obtain ⟨j,r,t⟩ := v
    simpa [shift] using eqn
  have move_inj (z : Axial) : Function.Injective (move z) := by
    intro u v eqn
    obtain ⟨i,x,y⟩ := u
    obtain ⟨j,r,t⟩ := v
    simpa [move] using eqn
  have corners : ∀ i j : Corner, corner i=corner j → i=j := by native_decide
  have terminals : ∀ i j : Terminal, terminal i=terminal j → i=j := by native_decide
  exact ⟨fun _ _ h => corners _ _ (move_inj _ h),
    fun _ _ h => (placed_unique h).2,
    fun _ _ h => terminals _ _ (shift_inj _ h),
    fun p => terminal_out a p.1 p.2⟩

def Fixed (L : ℕ) (b : Bool) (U : Finset (Hex L)) :=
  {x : Whole L b U // ∀e, ¬ Inside (Hex L) e → color x e=periodic e}

/-- The physical web with exactly the sites in U unretracted has one
independent full flower choice per member of U on the fixed exterior. -/
def fixedEquiv (L : ℕ) (b : Bool) (U : Finset (Hex L)) : Packing.States U ≃ Fixed L b U :=
  Equiv.ofBijective (fun q => ⟨embed L b U q,(fixed_iff _).mp ⟨q,rfl⟩⟩) <| by
    constructor
    · intro q r h
      exact (embed L b U).injective (congrArg Subtype.val h)
    · rintro ⟨x,h⟩
      obtain ⟨q,rfl⟩ := (fixed_iff x).mpr h
      exact ⟨q,rfl⟩

instance (L : ℕ) (b : Bool) (U : Finset (Hex L)) : Fintype (Fixed L b U) :=
  Fintype.ofEquiv _ (fixedEquiv L b U)

theorem fixed_card (L : ℕ) (b : Bool) (U : Finset (Hex L)) :
    Fintype.card (Fixed L b U)=21^U.card := by
  rw [←Fintype.card_congr (fixedEquiv L b U)]
  simp [Packing.States,Colors.local_card]

private def original {b : Bool} (x : Whole L b Finset.univ) : Global L :=
  ⟨color x,fun t ht => x.property.vertices t ht (by simp [deletedCorner]),x.property.boundary⟩

private def fromOriginal (b : Bool) (x : Global L) : Whole L b Finset.univ :=
  ⟨x.val,{
    vertices := fun t ht _ => x.property.1 t ht
    boundary := x.property.2
    deleted := by simp
    arcs := by simp
    fork := fun _ p => by
      rw [x.property.2 _ (Or.inr (outside L p))]
      exact (show ∀c : Color, distinct3 c (branch c).1 (branch c).2=true by decide) _ }⟩

/-- At the unretracted web the coloring coordinates agree with the original
signed or all-positive honeycomb, including both ends of each fork. -/
def univEquiv (L : ℕ) (b : Bool) :
    Whole L b Finset.univ ≃ HoneycombExpansion.Whole L b := by
  cases b
  · exact {
      toFun := original
      invFun := fromOriginal false
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  · exact {
      toFun := fun x => (⟨(original x,fun p => branch (periodic (legEdge L p))),
        fun p => ⟨rfl,x.property.fork rfl p⟩⟩ : GlobalFork L)
      invFun := fun x => fromOriginal true x.val.1
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun x => Subtype.ext <| Prod.ext (Subtype.ext rfl)
        (funext (fun p => (x.property p).1.symm)) }

theorem univ_color (L : ℕ) (b : Bool) (x : Whole L b Finset.univ) (e : Edge) :
    HoneycombExpansion.edgeValue L b (univEquiv L b x) e = color x e := by
  cases b <;> rfl

private theorem full_insert (q : Packing.States (Finset.univ : Finset (Hex L))) :
    (glue q : Fiber (Finset.univ : Finset (Hex L)) L).val = ((physicalFiber L).symm q).val := by
  funext e
  by_cases inside : Inside (Hex L) e
  · obtain ⟨⟨a,s⟩,rfl⟩ := inside
    have h := insert_site q (⟨a,Finset.mem_univ _⟩ : (Finset.univ : Finset (Hex L))) s
    exact h.trans (insert_site (fun a : Hex L => q ⟨a,Finset.mem_univ _⟩) a s).symm
  · exact ((glue q : Fiber (Finset.univ : Finset (Hex L)) L).property.2 e
      (fun h => inside (project_site h))).trans (((physicalFiber L).symm q).property.2 e inside).symm

theorem univ_embed (L : ℕ) (b : Bool) (q : Packing.States (Finset.univ : Finset (Hex L))) :
    univEquiv L b (embed L b _ q) = HoneycombExpansion.embedded L b q := by
  cases b
  · exact Subtype.ext (full_insert q)
  · exact Subtype.ext (Prod.ext (Subtype.ext (full_insert q)) rfl)

end MuThree.Application.ReducedHoneycomb
