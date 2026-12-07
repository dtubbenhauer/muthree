import MuThree.BinaryGeometryPrismTree

/-! ## Closing by the actual matching and removing the boundary digons

Each of the two subdivision vertices has an exterior link, the middle
segment of the subdivided rim edge, and a pendant leg. Closing the legs
by the matching makes a second edge between the same two vertices. The
digon rule removes those two vertices and reconnects the original rim
ports. The following partner comparison includes the unidentified edges
and every marked corner. -/
namespace MuThree.BinaryGeometry.MixedClosure
open BinaryRail MuThree.BinaryGeometry.Cells MuThree.BinaryGeometry.Web MuThree.BinaryGeometry.Disk
open MuThree.BinaryGeometry.Numbering MuThree.BinaryGeometry.Matching MuThree.BinaryGeometry.Marked
open MuThree.BinaryGeometry.Expansion MuThree.BinaryGeometry.PrismCut MuThree.BinaryGeometry.PrismTree

abbrev CoreFlag (p : Layout) := HalfEdge (Disk.Dart (binary p))

/-- The exterior face travels from b to a across the marked link. The x
subdivision is adjacent to a, and y is adjacent to b. -/
def outerPort (p : Layout) (l : Leg p) : CoreFlag p :=
  match l.2 with
  | .right => (.rim l.1.val,.forward)
  | .left => (.rim ((binary p).rimNext l.1.val),.backward)

def cornerAt (p : Layout) : CoreFlag p → Option (Leg p)
  | (.rim x,.forward) => if h : marks p x then some (⟨x,h⟩,.right) else none
  | (.rim x,.backward) => let y := (binary p).rimPrev x
                          if h : marks p y then some (⟨y,h⟩,.left) else none
  | _ => none

theorem find_outer (p : Layout) (l : Leg p) : cornerAt p (outerPort p l)=some l := by
  obtain ⟨x,k⟩ := l
  cases k <;> simp [cornerAt,outerPort,rimPrev_next,x.property]

theorem recover_outer (p : Layout) (h : CoreFlag p) (l : Leg p) (eq : cornerAt p h=some l) :
    outerPort p l=h := by
  obtain ⟨d,k⟩ := h
  cases d with
  | inside i => cases k <;> simp [cornerAt] at eq
  | rim x =>
    cases k <;> simp only [cornerAt] at eq
    · contradiction
    all_goals
      split at eq <;> simp at eq
      subst l
      simp [outerPort,rimNext_prev]

theorem opposite_ports (p : Layout) (l : Leg p) :
    (sewn (binary p)).partner (outerPort p l)=outerPort p (matching l) := by
  obtain ⟨x,k⟩ := l
  cases k <;> simp [outerPort,matching,other,SideMap.partner,sewn,Disk.Cells.step,Disk.Cells.back,rimPrev_next]

inductive Branch where | exterior | middle | pendant deriving DecidableEq

inductive MixedFlag (p : Layout) where
  | core (s : CoreFlag p)
  | inserted (l : Leg p) (b : Branch)

/-- Glue a supplied matching to the pendant ends. The other two branches
are inherited from the marked rim surgery of the original web. -/
def closedPartner (p : Layout) (pair : Leg p → Leg p) : MixedFlag p → MixedFlag p
  | .core s => match cornerAt p s with
    | none => .core ((sewn (binary p)).partner s)
    | some l => .inserted l .exterior
  | .inserted l .exterior => .core (outerPort p l)
  | .inserted l .middle => .inserted (matching l) .middle
  | .inserted l .pendant => .inserted (pair l) .pendant

/-- Name the original nonclosed branch by the concrete arc in the marked
rim patch. The middle branches are reversals, and the leg branch is the
surviving end identified by the selected-face erasure. -/
def originalArc : End → Branch → Point × Point
  | .left,.exterior => (.x,.a) | .right,.exterior => (.y,.b)
  | .left,.middle => (.x,.y) | .right,.middle => (.y,.x)
  | .left,.pendant => (.x,.legX) | .right,.pendant => (.y,.legY)

theorem real_patch (l : End) (k : Branch) :
    (originalArc l k ∈ insideRoute ∨ originalArc l k ∈ outsideRoute) ∧
    (legName (originalArc l k)=some l ↔ k=.pendant) ∧
    (onRoute (originalArc l k)=true ↔ k≠.pendant) := by
  cases l <;> cases k <;> decide

/-- Exactly two parallel edges at each marked corner, with the two
matching strands collapsed only at their original boundary endpoints. -/
theorem digon (p : Layout) (l : Leg p) :
    (∀ b, closedPartner p matching (.inserted l b)=.inserted (matching l) b ↔ b=.middle ∨ b=.pendant) ∧
    closedPartner p matching (.inserted l .exterior)=.core (outerPort p l) ∧ l≠matching l := by
  refine ⟨?_,rfl,(matching_involution l).2.symm⟩
  intro b; cases b <;> simp [closedPartner]

def nextAfterDigon (p : Layout) (s : CoreFlag p) : MixedFlag p :=
  match closedPartner p matching (.core s) with
  | .inserted l .exterior => closedPartner p matching (.inserted (matching l) .exterior)
  | flag => flag

theorem remove_all_digons (p : Layout) (s : CoreFlag p) :
    nextAfterDigon p s=.core ((sewn (binary p)).partner s) := by
  cases eq : cornerAt p s with
  | none => simp [nextAfterDigon,closedPartner,eq]
  | some l =>
    simp only [nextAfterDigon,closedPartner,eq]
    rw [←recover_outer p s l eq,opposite_ports]

/-- Every geometric cut in the mixed closure after digon removal consists
exactly of the three ports of the corresponding polygon prism. -/
theorem mixed_prism_cut (w : List Move) :
    let p := ofWord w
    (∀ s, nextAfterDigon p s=.core ((sewn (binary p)).partner s)) ∧
    (∀ s, splice (binary p) (binary p).glued (liftFlag (binary p) s)=
      liftFlag (binary p) ((sewn (binary p)).partner s)) ∧
    (∀ (j : NamedJoin p) (s : CoreFlag p),
      branch j.val (place (liftFlag _ s).1)≠branch j.val (place (liftFlag _ ((sewn _).partner s)).1) ↔
      ∃ b k, liftFlag _ s=gate p j b k) := by
  let p := ofWord w
  refine ⟨remove_all_digons p,prism_assembly _,?_⟩
  intro j s
  rw [←prism_assembly]
  exact crosses_iff_gate _ _ _

end MuThree.BinaryGeometry.MixedClosure
