import MuThree.BinaryGeometryCensus

/-! ## Three-edge cuts of the actual closed core

A polygon prism has two oppositely ordered cycles with one rung per
polygon side. For each shared side, remove its outer hub in each of the
two polygon prisms. Pair the three resulting ports across the seam. The
resulting half-edge partner is precisely the partner of the closed web
obtained by sewing the dissection. The statements are uniform in the
perimeters and remain valid when several joins meet one polygon.
-/
namespace MuThree.BinaryGeometry.PrismCut
open BinaryRail MuThree.BinaryGeometry.Cells MuThree.BinaryGeometry.Web MuThree.BinaryGeometry.Disk
open MuThree.BinaryGeometry.Numbering MuThree.BinaryGeometry.PolygonPigment

inductive Band (I : Type) where
  | inner (i : I) | outer (i : I)

abbrev Flag (I : Type) := Band I × Port

/-- Ordinary disjoint polygon prisms, before any cut. -/
def prism (c : Disk.Cells I) : Flag I → Flag I
  | (.inner i,.across) => (.outer i,.across)
  | (.outer i,.across) => (.inner i,.across)
  | (.inner i,.forward) => (.inner (c.next i),.backward)
  | (.inner i,.backward) => (.inner (c.prev i),.forward)
  | (.outer i,.forward) => (.outer (c.prev i),.backward)
  | (.outer i,.backward) => (.outer (c.next i),.forward)

theorem prism_twice (c : Disk.Cells I) (h : Flag I) : prism c (prism c h)=h := by
  obtain ⟨b,k⟩ := h
  cases b <;> cases k <;> simp [prism,c.next_prev,c.prev_next]

def flipPort : Port → Port
  | .across => .across | .forward => .backward | .backward => .forward

/-- Reconnect the exposed rung and the two cycle neighbors at each removed outer hub. -/
def bridge (c : Disk.Cells I) (active : I → Bool) : Flag I → Flag I
  | (.inner i,k) => (.inner i,k)
  | (.outer i,k) => if active i then prism c (.outer (c.mate i),flipPort k) else (.outer i,k)

def splice (c : Disk.Cells I) (active : I → Bool) (h : Flag I) := bridge c active (prism c h)

def liftHub (c : Disk.Cells I) : Disk.Dart c → Band I
  | .inside i => .inner i
  | .rim i => .outer i.val

def liftFlag (c : Disk.Cells I) (h : HalfEdge (Disk.Dart c)) : Flag I := (liftHub c h.1,h.2)

theorem surviving_hubs (c : Disk.Cells I) (b : Band I) :
    (∃ d, liftHub c d=b) ↔ (match b with | .inner _ => True | .outer i => c.glued i=false) := by
  cases b with
  | inner i => exact ⟨fun _ => trivial,fun _ => ⟨.inside i,rfl⟩⟩
  | outer i =>
    constructor
    · rintro ⟨d,h⟩; cases d with | inside => contradiction | rim x => cases h; exact x.property
    · exact fun h => ⟨.rim ⟨i,h⟩,rfl⟩

theorem prism_assembly (c : Disk.Cells I) (h : HalfEdge (Disk.Dart c)) :
    splice c c.glued (liftFlag c h)=liftFlag c ((sewn c).partner h) := by
  obtain ⟨d,k⟩ := h
  cases d with
  | inside i => cases k <;> simp [splice,bridge,prism,liftFlag,liftHub,SideMap.partner,sewn,
      Disk.Cells.reverse,Disk.Cells.step,Disk.Cells.back,flipPort] <;> split <;> simp
  | rim x => cases k <;> simp [splice,bridge,prism,liftFlag,liftHub,SideMap.partner,sewn,
      Disk.Cells.reverse,Disk.Cells.step,Disk.Cells.back,Disk.Cells.rimNext,Disk.Cells.rimPrev,flipPort] <;>
      split <;> simp

/-- A surviving port next to a removed hub is untouched before its own seam is sewn. -/
theorem untouched_neighbor (c : Disk.Cells I) (active : I → Bool) (onlyGlued : ∀ s, active s → c.glued s)
    (i : I) (glued : c.glued i) (k : Port) : bridge c active (prism c (.outer i,k)) = prism c (.outer i,k) := by
  have prev : active (c.prev i)=false := by
    cases h : active (c.prev i) <;> simp_all
    have := onlyGlued _ h; simp [c.isolated_prev i glued] at this
  have next : active (c.next i)=false := by
    cases h : active (c.next i) <;> simp_all
    have := onlyGlued _ h; simp [c.isolated_next i glued] at this
  cases k <;> simp [bridge,prism,next,prev]

/-- Closing one new seam performs exactly the three-port gluing on the old
partial core. Every remaining polygon cycle can therefore be cut in any order. -/
theorem additional_cut (c : Disk.Cells I) (old more : I → Bool)
    (active : ∀ i, old i → c.glued i) (newActive : ∀ i, more i → c.glued i)
    (separate : ∀ i, old i → more i=false) (h : Flag I) :
    splice c (fun i => old i || more i) h = bridge c more (splice c old h) := by
  unfold splice
  generalize e : prism c h = q
  obtain ⟨b,k⟩ := q
  cases b with
  | inner i => rfl
  | outer i =>
    cases ho : old i with
    | false => simp [bridge,ho]
    | true =>
      have mate : c.glued (c.mate i) := by simpa [c.glued_mate] using active i ho
      simp [bridge,ho,separate i ho]
      exact (untouched_neighbor c more newActive _ mate _).symm

private def paintBand (p : Layout) : Band (Side p) → Bool
  | .inner s => paint p s
  | .outer s => !paint p s

theorem cut_signs (p : Layout) (s : Side p) (k : Port) :
    paintBand p (prism (binary p) (.outer s,k)).1=paint p s := by
  have neq (i : Side p) : paint p i≠paint p ((binary p).next i) := web_colors p (.inside i,.forward)
  have next := neq s
  have prev := neq ((binary p).prev s)
  rw [(binary p).next_prev] at prev
  cases k with
  | across => rfl
  | forward => change (!(paint p ((binary p).prev s)))=paint p s; cases h : paint p ((binary p).prev s) <;> cases h' : paint p s <;> simp_all
  | backward => change (!(paint p ((binary p).next s)))=paint p s; cases h : paint p ((binary p).next s) <;> cases h' : paint p s <;> simp_all

end MuThree.BinaryGeometry.PrismCut
