import MuThree.BinaryGeometrySeam

/-! Every trivalent hub and each of its three branches can be recovered
from the signed clockwise list at a polygon corner. A signed edge is one
hub, its opposite sign is the opposite hub of that edge. Consecutive
terms in a corner's list identify the actual cycle link between them. -/
namespace MuThree.BinaryGeometry.Sectors
open BinaryRail MuThree.BinaryGeometry.Cells MuThree.BinaryGeometry.Web MuThree.BinaryGeometry.Disk
open MuThree.BinaryGeometry.Numbering MuThree.BinaryGeometry.Incidence MuThree.BinaryGeometry.FoamSites
open MuThree.BinaryGeometry.MixedClosure MuThree.BinaryGeometry.PhysicalMinimal MuThree.BinaryGeometry.MarkedCensus
open MuThree.BinaryGeometry.Matching

def stored (p : Layout) : Hub p → Signed
  | .inside s => rawAddress p s.val
  | .rim x => invert (rawAddress p x.val.val)

theorem mate_address (p : Layout) (s : Side p) (h : (binary p).glued s) :
    rawAddress p ((binary p).mate s).val = invert (rawAddress p s.val) := by
  cases eq : owner p s.val.1 s.val.2 with
  | none => simp [binary,isGlued,eq] at h
  | some jb =>
    obtain ⟨j,b⟩ := jb
    have bound := (owner_spec p s j b eq).1
    have mat : ((binary p).mate s).val=locate p j (!b) := by
      change (mate p s).val=_
      unfold mate; split <;> simp_all
    rw [mat,chord_address p j (!b) bound]
    simp [invert,rawAddress,eq]

theorem reversed (p : Layout) (d : Hub p) : stored p ((sewn _).reverse d)=invert (stored p d) := by
  cases d with
  | inside s =>
    by_cases h : (binary p).glued s
    · exact (show stored p ((sewn _).reverse (.inside s))=rawAddress _ ((binary p).mate s).val by simp [sewn,Disk.Cells.reverse,h,stored]).trans (mate_address _ _ h)
    · simp [sewn,Disk.Cells.reverse,h,stored]
  | rim x => simp [stored,sewn,Disk.Cells.reverse,invert]

/-- Read the hubs outgoing at a corner, in their actual cyclic order. -/
def around (p : Layout) (x : Exposed (binary p)) : List (Hub p) :=
  let c := binary p
  let b := c.prev x.val
  [.inside x.val] ++ (if c.glued b then [.inside (c.mate b)] else []) ++ [.rim (c.rimNext x)]

theorem names (p : Layout) (x : Exposed (binary p)) : (around p x).map (stored p)=actualSides p x := by
  by_cases h : (binary p).glued ((binary p).prev x.val)
  · simp [around,actualSides,h,stored,mate_address _ _ h]
  · simp [around,actualSides,h,stored]

theorem physical_star (p : Layout) (x : Exposed (binary p)) :
    (around p x).map (stored p)=railStar p (nameOf p x).val := by
  rw [names]
  let k := nameOf p x
  obtain ⟨y,hy,h⟩ := at_exposed_key p k
  have e : y=exposedKey p k := Subtype.ext hy
  rw [e,named_inverse] at h
  exact h.trans (geometry_stars p k.val k.property)

def pairs : List A→List (A×A)
  | [] => []
  | a::as => (a::as).zip (as++[a])

/-- Turn from one outgoing hub to the next along the clockwise sectors
of the actual web. The reverse on the target is the opposite bank of
the next numbered edge. -/
theorem actual_link (p : Layout) (x : Exposed (binary p)) (u v : Hub p)
    (inSector : (u,v)∈pairs (around p x)) :
    (sewn (binary p)).partner (u,.backward)=((sewn _).reverse v,.forward) := by
  let c := binary p
  have outer : c.reverse (.inside x.val)=.rim x := by simp [c,Disk.Cells.reverse,x.property]
  have rim : c.back (.rim (c.rimNext x))=.rim x := by simp [Disk.Cells.back,rimPrev_next]
  by_cases h : c.glued (c.prev x.val)
  · have hm : c.glued (c.mate (c.prev x.val)) := by simpa [c.glued_mate] using h
    have flip : c.reverse (.inside (c.mate (c.prev x.val)))=.inside (c.prev x.val) := by simp [Disk.Cells.reverse,hm,c.mate_mate]
    simp [around,pairs,show (binary p).glued ((binary p).prev x.val)=true from h] at inSector
    rcases inSector with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact congrArg (fun d=>(d,Port.forward)) flip.symm
    · simp [sewn,SideMap.partner,Disk.Cells.back,Disk.Cells.reverse,Disk.Cells.rimNext,h,c] at *
    · exact congrArg (fun d=>(d,Port.forward)) (rim.trans outer.symm)
  · simp [around,pairs,show ¬(binary p).glued ((binary p).prev x.val) from h] at inSector
    rcases inSector with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp [sewn,SideMap.partner,Disk.Cells.back,Disk.Cells.reverse,Disk.Cells.rimNext,h,c] at *
    · exact congrArg (fun d=>(d,Port.forward)) (rim.trans outer.symm)

/-- The signed cyclic lists cover every hub once as its outgoing bank
at the initial polygon vertex. -/
theorem covers (p : Layout) (d : Hub p) : ∃ x, d∈around p x := by
  let c := binary p
  cases d with
  | inside s =>
    by_cases h : c.glued s
    · let x : Exposed c := ⟨c.next (c.mate s),c.isolated_next _ (by simpa [c.glued_mate] using h)⟩
      refine ⟨x,?_⟩
      have pr : c.prev x.val=c.mate s := c.prev_next _
      have g : c.glued (c.prev x.val) := by rw [pr,c.glued_mate];exact h
      simp [around,show (binary p).glued ((binary p).prev x.val)=true from g,show (binary p).mate ((binary p).prev x.val)=s from pr ▸ c.mate_mate s]
    · exact ⟨⟨s,by simpa using h⟩,by simp [around]⟩
  | rim x => exact ⟨c.rimPrev x,by simp [around,c,rimNext_prev]⟩

end MuThree.BinaryGeometry.Sectors
