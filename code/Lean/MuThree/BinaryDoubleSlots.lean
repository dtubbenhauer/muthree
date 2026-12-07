import MuThree.BinaryDoubleEdges

/-! Decode every raw dart of a finite cap or letter. A west port is the
continuation of a body dart or passes to an east port. All remaining
edges either stay on the same sheet in a material polygon link or cross
at one of the marked pendant ends. -/
namespace MuThree.BinaryGeometry.DoubleSlots
open Cells Web Numbering Incidence MarkedCensus Schedule FragmentStars FragmentGraphs FoamSites MixedClosure
open DigonLaw DoubleOwners DoubleWires DoubleEdges
open MuThree.Double.Diagram

abbrev SEnd := Bool×FragmentGraphs.End

def ports : List Port := [.across,.backward,.forward]
def branches : List Branch := [.exterior,.middle,.pendant]

def live (q : Kind) : List FragmentGraphs.End :=
  (((if q=.left then [] else [false])++(if q=.right then [] else [true])).flatMap fun east =>
        (List.range 4).map (FragmentGraphs.End.port east)) ++
  ((owns q).flatMap fun i => [false,true].flatMap fun b =>
        ports.map (FragmentGraphs.End.hub i b)) ++
  ((marks q).flatMap fun v => [false,true].flatMap fun b =>
        branches.map (FragmentGraphs.End.corner v b))

def ends (q : Kind) := [false,true].flatMap fun b => (live q).map (fun a=>(b,a))

def toIndex (q : Kind) (u : SEnd) := idx q u.1 u.2

def atIndex (q : Kind) (i : Nat) : SEnd :=
  ((ends q).find? (fun u=>toIndex q u=i)).getD (false,.port false 0)

def left : SEnd→Bool | (_,.port false _) => true | _ => false
def right : SEnd→Bool | (_,.port true _) => true | _ => false
def body (a : SEnd) := !left a && !right a

def vertexTurn (u : SEnd) : SEnd :=
  let s := u.1
  (s,match u.2 with
  | .hub i b k => .hub i b (if s then turn (turn k) else turn k)
  | .corner i b k => .corner i b (arcType b (if s then turn (turn (member b k)) else turn (member b k)))
  | e => e)

/-- The semantic local classification is checked against *the mate array
itself*. An occurrence on the second sheet carries reversed rotation and
port number 7−row. -/
def material (q : Kind) : List Link :=
  (owns q).map (fun e=>(FragmentGraphs.End.hub e false .across,FragmentGraphs.End.hub e true .across)) ++
    (rows q).zipIdx.flatMap (fun (r,v)=>cornerLinks v r)

def category (q : Kind) (a b : SEnd) := if a.1=b.1 then
  if left a || left b then
    decide ((a.2,b.2)∈westLinks q ∨ (b.2,a.2)∈westLinks q)
  else
    decide ((a.2,b.2)∈material q ∨ (b.2,a.2)∈material q) && (body a || body b)
  else match a.2,b.2 with
    | .corner i s .pendant,.corner j t .pendant => i=j && s==t && decide (i∈marks q)
    | _,_ => false

set_option maxRecDepth 10000 in
theorem decoded (q : Kind) : ∀ i : Fin (raw q).size,
    let a := atIndex q i
    let b := atIndex q (mate (raw q) i)
    a∈ends q ∧ toIndex q a=i.val ∧ mate (raw q) i<(raw q).size ∧
    category q a b=true ∧ atIndex q (rot (boundary q) i)=vertexTurn a ∧
    (left a=true ↔ q≠.left ∧ i.val<8) ∧
    (right a=true ↔ q≠.right ∧ (if q=.left then 0 else 8)≤i.val ∧ i.val<boundary q) ∧
    (body a=true ↔ boundary q≤i.val) := by cases q <;> native_decide

set_option maxRecDepth 10000 in
theorem encoding (q : Kind) : (ends q).all (fun a => decide (
    toIndex q a<(raw q).size ∧ atIndex q (toIndex q a)=a))=true := by cases q <;> native_decide

theorem from_names (q : Kind) {a : SEnd} (h : a∈ends q) :
    toIndex q a<(raw q).size ∧ atIndex q (toIndex q a)=a := by
  exact of_decide_eq_true (List.all_eq_true.mp (encoding q) a h)

theorem right_directions (q : Kind) : ∀ i : Fin (raw q).size, let a := atIndex q i
    let b := atIndex q (mate (raw q) i)
    (left a=true → body b=true ∨ right b=true) ∧ (right a=true → body b=true ∨ left b=true) := by
  cases q <;> native_decide

end MuThree.BinaryGeometry.DoubleSlots
