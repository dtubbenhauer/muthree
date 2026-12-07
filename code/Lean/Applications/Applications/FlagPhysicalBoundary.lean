import Applications.FlagPhysicalOrder
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-! An aligned cut for every physical witness of 1B.1. The two small
examples walk the exterior face of the literal rotation graph. In the
binary layout we follow the actual exterior rim cycle, discard unmarked
links and read the bipartite color at the first leaf of each marked link. -/
noncomputable section
namespace MuThree.Application.FlagPhysicalBoundary
open MuThree.BinaryGeometry MuThree.SmallWebs BinaryRail
open Cells Disk Matching FoamSites DigonLaw Traversal Fitting Census WebFaces MixedClosure
open FlagOriginal MuThree.FlagLabels

def paired : List ℕ → List (ℕ×ℕ)
  | a::b::ls => (a,b)::paired ls
  | _ => []

def smallPairs (W : SmallWebs.Web) (start : ℕ) :=
  paired (((SmallWebs.walk W start).filter (·<W.b)).reverse)

def testSmall (W : SmallWebs.Web) (start : ℕ) :=
  let ps:=smallPairs W start
  (ps.flatMap (fun (a,b)=>[a,b])).mergeSort==(List.range W.b) &&
    ps.all (fun (a,b)=>SmallWebs.matching W a==b && W.coloring[a]! != W.coloring[b]!)

def smallSigns (W : SmallWebs.Web) (start : ℕ) := (smallPairs W start).map (fun t=>W.coloring[t.1]!)

set_option maxRecDepth 15000 in
theorem both_small : testSmall flower 0=true ∧ testSmall theta 5=true ∧
    2*(smallSigns flower 0).length=flower.b ∧ 2*(smallSigns theta 5).length=theta.b := by native_decide

abbrev Rim (w : List Move) := Exposed (binary (ofWord w))

def rim (w : List Move) : Equiv.Perm (Rim w) where
  toFun:=(binary (ofWord w)).rimNext
  invFun:=(binary (ofWord w)).rimPrev
  left_inv:=rimPrev_next _
  right_inv:=rimNext_prev _

theorem around (w : List Move) (x y : Rim w) : (rim w).SameCycle x y := by
  induction MuThree.BinaryGeometry.Rim.single_exterior_rim (ofWord w) x y with
  | start => exact Equiv.Perm.SameCycle.refl _ _
  | next _ ih => exact ih.apply_right
  | prev _ ih => exact ih.inv_apply_right

/-- For a singleton cycle Mathlib uses the empty list; we include the
starting vertex explicitly in this case. Thus this construction applies
regardless of the starting exposed side. -/
def boundaryWalk (w : List Move) (x : Rim w) : List (Rim w) := by
  classical
  letI:=Fintype.ofList (cornerRoster w).items (cornerRoster w).full
  exact if x∈(rim w).support then (rim w).toList x else [x]

theorem boundaryRoster (w : List Move) (x : Rim w) :
    (boundaryWalk w x).Nodup ∧ ∀y,y∈boundaryWalk w x := by
  classical
  letI:=Fintype.ofList (cornerRoster w).items (cornerRoster w).full
  unfold boundaryWalk
  split_ifs with live
  · exact ⟨Equiv.Perm.nodup_toList _ _,fun y=>Equiv.Perm.mem_toList_iff.mpr ⟨around w x y,live⟩⟩
  · have fixed:rim w x=x:=Equiv.Perm.notMem_support.mp live
    refine ⟨by simp,fun y=>?_⟩
    obtain ⟨t,eq⟩:=around w x y
    have same:(rim w ^ t) x=x:=Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self fixed t
    simp [←eq,same]

def mark? (w : List Move) (y : Rim w) : Option (MarkedCorner (ofWord w)) :=
  if h:Marked.marks (ofWord w) y=true then some ⟨y,h⟩ else none

theorem mark_some {w : List Move} {x : Rim w} {z : MarkedCorner (ofWord w)}
    (h : mark? w x=some z) : x=z.val := by
  unfold mark? at h
  split at h
  · exact congrArg Subtype.val (Option.some.inj h)
  · contradiction

def markedWalk (w : List Move) (x : Rim w) : List (MarkedCorner (ofWord w)) :=
  (boundaryWalk w x).filterMap (mark? w)

theorem marked_perm (w : List Move) (x : Rim w) : (markedWalk w x).Perm (markedRoster w).items := by
  classical
  have nd : (markedWalk w x).Nodup:=by
    unfold markedWalk
    exact (boundaryRoster w x).1.filterMap (fun _ _ _ h g=>(mark_some h).trans (mark_some g).symm)
  apply (List.perm_ext_iff_of_nodup nd (markedRoster w).distinct).mpr
  intro y
  have here:y∈markedWalk w x:=by
    apply List.mem_filterMap.mpr
    exact ⟨y.val,(boundaryRoster w x).2 _,by simp [mark?,y.property]⟩
  exact ⟨fun _=>(markedRoster w).full _,fun _=>here⟩

def binarySigns (w : List Move) := (markedWalk w (rimStart w)).map (fun y=>
  Planar.openColor (ofWord w) (.leaf (y,End.right)))

theorem opposite (w : List Move) (c : MarkedCorner (ofWord w)) :
    Planar.openColor (ofWord w) (.leaf (c,End.right))≠Planar.openColor (ofWord w) (.leaf (c,End.left)) := by
  have h:=PolygonPigment.web_colors (ofWord w) (outerPort _ (c,End.right))
  rw [opposite_ports] at h
  exact h

theorem binary_size (n : ℕ) (hn : 4≤n) : Boundary (binarySigns (wordFor n)) n := by
  let w:=wordFor n
  let a:=encode w (Numbering.realize _ (fun _=>false))
  apply Boundary.binary hn a
  rw [leg_count,binarySigns,List.length_map,(marked_perm _ _).length_eq,roster_count]
  omega

def signs (n : ℕ) := if n=2 then smallSigns flower 0 else if n=3 then smallSigns theta 5 else binarySigns (wordFor n)

theorem aligned (n : ℕ) (hn : 2≤n) : Boundary (signs n) n := by
  unfold signs
  split_ifs with h t
  · subst n; exact .flower both_small.2.2.1
  · subst n; exact .theta both_small.2.2.2
  · exact binary_size n (by omega)

end MuThree.Application.FlagPhysicalBoundary
