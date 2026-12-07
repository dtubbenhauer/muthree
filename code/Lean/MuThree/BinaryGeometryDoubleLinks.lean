import MuThree.BinaryGeometryFragmentGraphs

/-! Recover every link recorded at a corner of the geometric double.
The interior links in an open star follow successive list entries. The
closing link either joins the list endpoints or traverses the marked rim
patch, whose two pendant ends change sheets. -/
namespace MuThree.BinaryGeometry.DoubleLinks
open MuThree.BinaryGeometry.Cells MuThree.BinaryGeometry.Disk MuThree.BinaryGeometry.Web
open MuThree.BinaryGeometry.Sectors MuThree.BinaryGeometry.Doubled MuThree.BinaryGeometry.MixedClosure
open MuThree.BinaryGeometry.Incidence MuThree.BinaryGeometry.Expansion MuThree.BinaryGeometry.Matching
open MuThree.BinaryGeometry.Marked MuThree.BinaryGeometry.FoamSites MuThree.BinaryGeometry.PrismCut
open MuThree.BinaryGeometry.Numbering MuThree.BinaryGeometry.PhysicalMinimal MuThree.BinaryGeometry.MarkedCensus

def successive (vs : List A) := vs.zip vs.tail
theorem successive_before_wrap (p : Layout) (x : Exposed (binary p)) (u v : Hub p)
    (h : (u,v)∈successive (around p x)) :
    (u,v)∈pairs (around p x) ∧ cornerAt p (u,.backward)=none := by
  by_cases ch : (binary p).glued ((binary p).prev x.val)
  · simp [around,successive,ch] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [around,ch,pairs,cornerAt]
  · simp [around,successive,ch] at h
    obtain ⟨rfl,rfl⟩ := h
    simp [around,ch,pairs,cornerAt]

theorem adjacent (p : Layout) (sheet : Bool) (x : Exposed (binary p)) (u v : Hub p)
    (h : (u,v)∈successive (around p x)) :
    partner p (sheet,.core (u,.backward))=(sheet,.core ((sewn _).reverse v,.forward)) := by
  obtain ⟨phys,unmarked⟩ := successive_before_wrap p x u v h
  simp [partner,closedPartner,unmarked,actual_link _ _ _ _ phys]

def firstHub (x : Exposed (binary p)) : Hub p := .inside x.val
def lastHub (x : Exposed (binary p)) : Hub p := .rim ((binary p).rimNext x)

theorem endpoints (p : Layout) (x : Exposed (binary p)) :
    (around p x).head?=some (firstHub x) ∧ (around p x).getLast?=some (lastHub x) ∧
    (sewn _).reverse (firstHub x)=.rim x := by
  by_cases ch : (binary p).glued ((binary p).prev x.val)
  all_goals simp [around,ch,firstHub,lastHub,sewn,Disk.Cells.reverse,x.property]

theorem ordinary_wrap (p : Layout) (sheet : Bool) (x : Exposed (binary p)) (h : marks p x=false) :
    partner p (sheet,.core (lastHub x,.backward))=(sheet,.core ((sewn _).reverse (firstHub x),.forward)) := by
  have last : (lastHub x,firstHub x)∈pairs (around p x) := by
    by_cases ch : (binary p).glued ((binary p).prev x.val) <;> simp [around,pairs,ch,firstHub,lastHub]
  rw [partner,closedPartner]
  simp [cornerAt,lastHub,rimPrev_next,h,←actual_link _ _ _ _ last]

theorem marked_wrap (p : Layout) (sheet : Bool) (x : MarkedCorner p) :
    partner p (sheet,.core (lastHub x.val,.backward))=(sheet,.inserted (x,.left) .exterior) ∧
    partner p (sheet,.core ((sewn _).reverse (firstHub x.val),.forward))=(sheet,.inserted (x,.right) .exterior) ∧
    partner p (sheet,.inserted (x,.left) .middle)=(sheet,.inserted (x,.right) .middle) ∧
    ∀ b, partner p (sheet,.inserted (x,b) .pendant)=(!sheet,.inserted (x,b) .pendant) := by
  have left := find_outer p (x,End.left)
  have right := find_outer p (x,End.right)
  change cornerAt p (lastHub x.val,.backward)=some (x,.left) at left
  change cornerAt p (.rim x.val,.forward)=some (x,.right) at right
  simp [partner,closedPartner,(endpoints p x.val).2.2,left,right,matching,other]

theorem opposite_edge (p : Layout) (sheet : Bool) (d : Hub p) :
    partner p (sheet,.core (d,.across))=(sheet,.core ((sewn _).reverse d,.across)) := by
  cases d <;> rfl

end MuThree.BinaryGeometry.DoubleLinks
