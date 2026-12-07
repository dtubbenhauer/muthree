import MuThree.OrdinaryPigmentSites
import MuThree.OrdinaryMixedCut

/-! Incidence at the true signed axial boundary. Each mating pair lies on
one outside side of the physical ribbon: in one of the two directions the
outside face walk goes from the first free ray, over the short material
edge, directly to the second free ray. The signs of those two legs differ.
Grafting at the negative one consequently replaces each such two-leg
interval by a three-leg interval incident to one oriented tripod vertex. -/
namespace MuThree.OrdinaryForkSites
open StripAxial OrdinaryMixed

def original (p:P) := p.1%9==3
def sign (ss:List SplitSide) (v:P) :=
  match ss.find? (fun s=>s.first=v || s.second=v) with
  | none=>original v
  | some s=>if s.first=v then !original s.base.1 else original s.base.1

def nextAfter (v:Vertex) (a:Ray→Bool) (b:Ray→Bool) :=
  (List.range 3).any (fun j=>a v.rays[j]! && b v.rays[(j+1)%3]!)
def goes (v w:Vertex) :=
  nextAfter v Ray.free (fun r=> !r.free && r.target==w.point) &&
  nextAfter w (fun r=> !r.free && r.target==v.point) Ray.free

def pairFacts (c:Chart) : Option Bool := do
  let vs←vertices c;let ss←splits (tiles c) (marks c)
  let rows←vs.mapM (fun (v:Vertex)=>do
    let sides:=v.rays.filter (fun a=> !a.free)
    let colors:=sides.all (fun a=>sign ss v.point != sign ss a.target)
    if !v.rays.any Ray.free then return colors
    let w←otherEnd vs v
    return colors && sign ss v.point != sign ss w.point &&
      (w.rays.filter Ray.free).length==1 && (v.rays.filter Ray.free).length==1 &&
      (goes v w != goes w v) && (otherEnd vs w==some v))
  return rows.all id

set_option maxRecDepth 50000 in
private theorem finite : StripSix.options.all (fun w=>StripSix.options.all (fun e=>
    pairFacts ⟨w,e⟩==some true))=true := by native_decide

theorem consecutive_arcs (c:Chart) : pairFacts c=some true :=
  beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp finite c.west (StripSix.all_options _)) c.east (StripSix.all_options _))

inductive End (A:Type) where
  | retained (arc:A)
  | branch (arc:A) (which:Bool)
  deriving DecidableEq

def atTripod {A:Type} (a:A) (firstPositive:Bool) : List (End A) :=
  if firstPositive then [.retained a,.branch a false,.branch a true] else [.branch a false,.branch a true,.retained a]

def boundary {A:Type} (xs:List A) (which:A→Bool) := xs.flatMap (fun a=>atTripod a (which a))

theorem tripods {A:Type} (xs:List A) (which:A→Bool) :
    (boundary xs which).length=3*xs.length := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    change ((atTripod a (which a))++boundary xs which).length=_
    rw [List.length_append,ih];cases which a <;> simp [atTripod] <;> omega

end MuThree.OrdinaryForkSites
