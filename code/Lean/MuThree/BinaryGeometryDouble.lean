import MuThree.BinaryGeometryPlanar

/-! The physical mirror double of the binary polygon web. The upper sheet
has the original rotation at each trivalent hub. The lower sheet reverses
the rotation. Sheets meet exactly along corresponding pendant legs. -/
namespace MuThree.BinaryGeometry.Doubled
open BinaryRail MuThree.BinaryGeometry.Cells MuThree.BinaryGeometry.Web MuThree.BinaryGeometry.Disk
open MuThree.BinaryGeometry.DigonLaw MuThree.BinaryGeometry.MixedClosure MuThree.BinaryGeometry.Matching
open MuThree.BinaryGeometry.FoamSites MuThree.BinaryGeometry.PrismCut

abbrev Flag (p : Layout) := Bool × MixedFlag p

def partner (p : Layout) : Flag p → Flag p
  | (s,.core h) => (s,closedPartner p matching (.core h))
  | (s,.inserted l .pendant) => (!s,.inserted l .pendant)
  | (s,.inserted l .middle) => (s,.inserted (matching l) .middle)
  | (s,.inserted l .exterior) => (s,.core (outerPort p l))

theorem untouched (p : Layout) (h : CoreFlag p) (eq : cornerAt p h=none) :
    cornerAt p ((sewn _).partner h)=none := by
  cases eo : cornerAt p ((sewn _).partner h) with
  | none => rfl
  | some l =>
    have e := congrArg (sewn (binary p)).partner (recover_outer p _ l eo)
    rw [opposite_ports p l,partner_involution] at e
    have bad := find_outer p (matching l)
    rw [e,eq] at bad
    contradiction

theorem involution (p : Layout) (h : Flag p) : partner p (partner p h)=h := by
  rcases h with ⟨s,h⟩
  cases h with
  | core a =>
    cases eq : cornerAt p a with
    | none => simp [partner,closedPartner,eq,untouched p a eq,partner_involution]
    | some l => simp [partner,closedPartner,eq,recover_outer p a l eq]
  | inserted l k => cases k <;> simp [partner,closedPartner,find_outer,(matching_involution _).1]

theorem crosses_sheet (p : Layout) (h : Flag p) :
    (partner p h).1≠h.1 ↔ ∃l, h.2=.inserted l .pendant := by
  rcases h with ⟨s,h⟩
  cases h with
  | core a => simp [partner]
  | inserted l k => cases k <;> simp [partner]

def localTurn : MixedFlag p→MixedFlag p
  | .core (d,k) => .core (d,turn k)
  | .inserted l b => .inserted l (arcType (fromEnd l.2) (turn (member (fromEnd l.2) b)))

def turnSheet (p : Layout) (h : Flag p) : Flag p :=
  (h.1,if h.1 then localTurn (localTurn h.2) else localTurn h.2)

theorem third_turn (h : MixedFlag p) : localTurn (localTurn (localTurn h))=h := by
  cases h with
  | core s => obtain ⟨d,k⟩ := s; cases k <;> rfl
  | inserted l k => obtain ⟨x,b⟩ := l; cases b <;> cases k <;> rfl

theorem reflected (p : Layout) (h : MixedFlag p) :
    (turnSheet p (false,(turnSheet p (true,h)).2)).2=h := third_turn h

def faceStep (p : Layout) (h : Flag p) := turnSheet p (partner p h)

end MuThree.BinaryGeometry.Doubled
