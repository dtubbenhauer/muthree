import MuThree.StripAxialDarts

/-! The actual mixed axial ribbons for *every* chart. At a bivalent
honeycomb corner the boundary leg belongs to its unique selected tile.
At a subdivision vertex it belongs to the marked exposed side's owner.
Join the two legs in the same tile; in each chart both are in the same
slab. This restores exactly one two-sided digon for each gray pair. -/
namespace MuThree.OrdinaryMixed
open StripAxial MuThree.Double.Diagram
open MuThree.StripSix (options all_options)

/-- Identify the selected face carrying a boundary leg, from the literal
honeycomb coordinates and the marked edge subdivision. -/
def owner (fs : List P) (split : List SplitSide) (p : P) : Option P :=
  match split.find? (fun t=>t.first=p || t.second=p) with
  | some s => some s.owner
  | none => match fs.filter (fun t=>(tilePoints t).contains p) with | [t]=>some t | _=>none

structure Vertex where
  point : P
  rays : List Ray
  petal : Option P
  deriving DecidableEq, Repr, Inhabited

def vertices (c : Chart) : Option (List Vertex) := do
  let fs:=tiles c;let split←splits fs (marks c);let ss←stars c
  ss.mapM fun s=>do
    if s.rays.any Ray.free then
      let f←owner fs split s.atPoint
      return ⟨s.atPoint,s.rays,some f⟩
    return ⟨s.atPoint,s.rays,none⟩

def halfPorts (b : Option Bool) := if b.isSome then 3 else 0

def across (a : Address) : Address := ⟨a.target,a.origin,a.free,a.sheet⟩

def otherEnd (vertices : List Vertex) (v : Vertex) : Option Vertex := do
  let f←v.petal
  let [u] := vertices.filter (fun w=>w.petal=some f && w.point != v.point) | none
  return u

/-- A physical coordinate-ray is tagged on matching arcs, because their
material short edge sometimes has the same two end vertices. -/
def singleFrame (c : Chart) : Option Frame := do
  let vs←vertices c
  let west:=halfPorts c.west;let east:=halfPorts c.east;let bound:=west+east
  let size:=bound+3*vs.length
  let mut g:=Array.replicate size size
  let mut names:=Array.replicate size (default:Address)
  let mut border : List Port := []
  for h in [:vs.length] do
    let v:=vs[h]!
    guard (v.rays.length=3)
    for k in [:3] do
      let ray:=v.rays[k]!
      let i:=bound+3*h+k
      let endpoint←if ray.free then some (←otherEnd vs v).point else some ray.target
      let name:Address:=⟨v.point,endpoint,ray.free,false⟩
      names:=names.set! i name
      match vs.findIdx? (fun a=>a.point=endpoint) with
      | some j =>
        let back←vs[j]!.rays.findIdx? (fun a=>if ray.free then a.free else !a.free && a.target=v.point)
        g:=g.set! i (bound+3*j+back)
      | none =>
        guard (!ray.free && endpoint.2=v.point.2)
        border:=⟨decide (7≤endpoint.1),false,v.point.2,i⟩::border
  let ports:=border.mergeSort portLE
  guard (ports.length=bound)
  for j in [:bound] do
    let k:=ports[j]!.dart
    g:=(g.set! j k).set! k j
    names:=names.set! j (if j<west then names[k]! else across names[k]!)
  guard (valid bound g)
  return ⟨west,east,g,names⟩

def frame (c : Chart) : Frame := (singleFrame c).getD ⟨0,0,#[],#[]⟩

def facts (c : Chart) := let f:=frame c
  f.west=halfPorts c.west ∧ f.east=halfPorts c.east ∧ f.bound≤f.graph.size ∧
  (∀ i : Fin f.graph.size, let j:=f.other i; j<f.graph.size ∧ f.other j=i.val ∧
    (i.val<f.bound → f.bound≤j) ∧ (if i.val<f.west ∨ j<f.west then f.name i=f.name j else across (f.name i)=f.name j) ∧
    (f.bound≤i.val → inSlab c (f.name i).origin=true ∧ f.bound≤rot f.bound i ∧ rot f.bound i<f.graph.size)) ∧
  ∀ i j : Fin f.graph.size, f.bound≤i.val → f.bound≤j.val → f.name i=f.name j → i=j
instance (c : Chart) : Decidable (facts c) := by unfold facts; dsimp only;infer_instance

def two (w e : Option Bool) (b : Bool) := ∀i : Fin 3,
  let f:=frame ⟨w,some b⟩;f.name (f.west+i)=shift 1 ((frame ⟨some b,e⟩).name i)
instance (w e : Option Bool) (b : Bool) : Decidable (two w e b) := by unfold two;infer_instance

set_option maxRecDepth 50000 in
private theorem finite : options.all (fun w=>options.all (fun e=>(singleFrame ⟨w,e⟩).isSome && decide (facts ⟨w,e⟩)))=true ∧
    options.all (fun w=>[false,true].all (fun b=>options.all (fun e=>decide (two w e b))))=true := by native_decide

theorem actual (c : Chart) : singleFrame c=some (frame c) ∧ facts c := by
  obtain ⟨w,e⟩:=c
  have h:=List.all_eq_true.mp (List.all_eq_true.mp finite.1 w (all_options w)) e (all_options e)
  rw [Bool.and_eq_true] at h
  refine ⟨?_,of_decide_eq_true h.2⟩
  cases eq:singleFrame ⟨w,e⟩ with
  | some f=>simp [frame,eq]
  | none=>simp [eq] at h

theorem adjacent (w e : Option Bool) (b : Bool) : two w e b :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp finite.2 w (all_options w)) b (by cases b <;> simp)) e (all_options e))

theorem across_twice (a : Address) : across (across a)=a := rfl
theorem across_shift (u : Int) (a : Address) : across (shift u a)=shift u (across a) := rfl

end MuThree.OrdinaryMixed
