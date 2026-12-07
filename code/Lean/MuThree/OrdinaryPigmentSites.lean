import MuThree.OrdinaryMixedPanels
import MuThree.OrdinaryRedIndices

/-! Actual gray half-edges, unzipped branches, long/short landings and
Khovanov pigments at every vertex of every axial single-sheet chart.
Tile coordinates and split sides come from the same source as the mixed cut.
-/
namespace MuThree.OrdinaryPigmentSites
open StripAxial
open StripChainGeometry (translate)
open RedGrading Pigments
open MuThree.BinaryGeometry.FoamColors (primary)

inductive Position where
  | topWest | bottomWest | topEast | bottomEast | upper | lower
  deriving DecidableEq,Repr

def relative : Position→P
  | .topWest=>(-1,0) | .bottomWest=>(0,-1) | .topEast=>(0,1) | .bottomEast=>(1,0)
  | .upper=>(-1,1) | .lower=>(1,-1)

def markedAt (c:Chart) : Position→Bool
  | .topWest=>c.west.getD false | .bottomWest=>(c.west.map (!·)).getD false
  | .topEast=>c.east.getD false | .bottomEast=>(c.east.map (!·)).getD false
  | _=>false

def redDegree (c:Chart) : Position→Nat
  | .topWest | .bottomWest=>if c.west.isSome then 3 else 2
  | .topEast | .bottomEast=>if c.east.isSome then 3 else 2
  | _=>2

def expanded (t : SplitSide) := [edge t.base.1 t.first,edge t.first t.second,edge t.second t.base.2]
def rim (ss:List SplitSide) (p:P) := (tileSides p).flatMap (fun e=>
  match ss.find? (fun s=>s.base=e) with | none=>[e] | some s=>expanded s)

def redOwners (fs:List P) (ss:List SplitSide) (e:Edge) :=
  fs.filter (fun p=>p.1!=p.2 && (rim ss p).contains e)
def atGray (es:List Edge) (p:P) := (neighbors es p).length==2
def isShort (es:List Edge) (e:Edge) := atGray es e.1 && atGray es e.2
def contact (fs:List P) (ss:List SplitSide) (e:Edge) := (redOwners fs ss e).length==2
def shortContacts (fs:List P) (ss:List SplitSide) (p:P) :=
  (rim ss p).filter (fun e=> isShort (splitEdges fs ss) e && contact fs ss e)
def tint (p:P) := p.2-p.1==2 || p.2-p.1==(-1)
def paint (fs:List P) (ss:List SplitSide) (es:List Edge) (v:P) (r:Ray) : Root :=
  if r.free then .zeta else
    let e:=edge v r.target
    match redOwners fs ss e with
    | [p]=> primary (if isShort es e then !tint p else tint p)
    | _ =>.zeta

def inspect (c:Chart) (r:Position) : Option Bool := do
  let fs:=tiles c;let ss←splits fs (marks c);let es:=splitEdges fs ss
  let p:=relative r;let sides:=rim ss p
  let vs:=(sides.flatMap (fun x=>[x.1,x.2])).eraseDups
  let gray:=vs.filter (atGray es)
  let short:=sides.filter (isShort es)
  let neigh:=sides.filter (contact fs ss)
  let g:=((if markedAt c r then 4 else 3)-redDegree c r)
  return fs.contains p && (sides.length==(if markedAt c r then 8 else 6)) &&
     neigh.length==redDegree c r && gray.length==2*g && short.length==g &&
     (shortContacts fs ss p).isEmpty &&
     gray.all (fun v=>OrdinaryMixed.owner fs ss v==some p) &&
     short.all (fun e=>redOwners fs ss e==[p] && gray.contains e.1 && gray.contains e.2) &&
     neigh.all (fun e=>(redOwners fs ss e).contains p && (redOwners fs ss e).any (fun q=>tint p != tint q))

def proper (c:Chart) : Option Bool := do
  let fs:=tiles c;let ss←splits fs (marks c);let es:=splitEdges fs ss;let vs←stars c
  return vs.all (fun v=> (v.rays.length==3) && decide ((v.rays.map (paint fs ss es v.atPoint)).Nodup))

def positions : List Position := [.topWest,.bottomWest,.topEast,.bottomEast,.upper,.lower]
private theorem among (r:Position) : r∈positions := by cases r <;> decide

set_option maxRecDepth 100000 in
private theorem finite : StripSix.options.all (fun w=>StripSix.options.all (fun e=>
    let c:Chart:=⟨w,e⟩;proper c==some true && positions.all (fun r=>inspect c r==some true)))=true := by native_decide

private theorem chart_facts (c:Chart) : proper c=some true ∧ ∀ r,inspect c r=some true := by
  have h:=List.all_eq_true.mp (List.all_eq_true.mp finite c.west (StripSix.all_options _)) c.east (StripSix.all_options _)
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1,fun r=>beq_iff_eq.mp (List.all_eq_true.mp h.2 r (among _))⟩

theorem proper_paint (c:Chart) : proper c=some true := (chart_facts _).1
theorem physical_faces (c:Chart) (r:Position) : inspect c r=some true := (chart_facts _).2 r

/-- Look for the actual side labelled by the neighboring selected tile.
A red landing is short exactly when both physical ends belong to the gray pair. -/
def landing (c:Chart) (r:Position) (neighbor:P) :=
  let fs:=tiles c;let ss:=(splits fs (marks c)).getD []
  (shortContacts fs ss (relative r)).any (fun s=>(redOwners fs ss s).contains neighbor)

theorem contact_free (c:Chart) (r:Position) (q:P) : landing c r q=false := by
  have ok:=physical_faces c r
  cases h:splits (tiles c) (marks c) with
  | none=>simp [inspect,h] at ok
  | some ss=>
    simp only [inspect,h,Option.bind_some,bind,pure,Option.some.injEq] at ok
    have empty:(shortContacts (tiles c) ss (relative r)).isEmpty=true:=by
      simp only [Bool.and_eq_true] at ok;exact ok.1.1.1.2
    simp [landing,h,List.isEmpty_iff.mp empty]

end MuThree.OrdinaryPigmentSites
