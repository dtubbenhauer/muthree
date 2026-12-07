import MuThree.StripAxialGraph
import WebReduction.Tables

/-! Six-port Kuperberg reduction on the actual axial ribbons. The named
states are the boundary-fixed cyclic dart lists of Appendix C's six webs. -/
set_option Elab.async false
namespace MuThree.StripSix
open MuThree.Double.Diagram MuThree.StripAxial
def basis : Array Graph := #[
  #[5,4,3,2,1,0],
  #[5,6,7,10,11,0,1,2,9,8,3,4],
  #[6,7,3,2,10,11,0,1,9,8,4,5],
  #[6,7,8,9,10,11,0,1,2,3,4,5],
  #[6,7,13,16,17,11,0,1,9,8,12,5,10,2,15,14,3,4],
  #[6,16,17,11,13,14,0,9,12,7,15,3,8,4,5,10,1,2]]
def leaf (n : Nat) (g : Graph) : Option Table := do
  let form←terminal n g
  if n=0 then
    if form.isEmpty then return addEntry {} (0,0) 1 else failure
  else
    if n≠6 then failure else
      let i←basis.idxOf? form
      return addEntry {} (i,0) 1

def step (b : Nat) (g : Graph) (visit : Visit) (cache : Cache) : Option Table × Cache :=
  match chooseFace b g with
  | none=>(leaf b g,cache)
  | some f=>
    let (u,next):=follow visit (smooth b g f false) cache
    if f.length=2 then (u.map (fun x=>quantum x false),next) else
      let (v,last):=follow visit (smooth b g f true) next
      ((do return addTable (←u) (←v)),last)

def memo (b : Nat) : Nat→Visit
  | 0,_,cache=>(none,cache)
  | k+1,g,cache=> match cache.get? (k,g) with
    | some t=>(t,cache)
    | none=>let (v,c):=step b g (memo b k) cache
            (v,c.insert (k,g) v)

def reduce (b : Nat) (g : Graph) : Option Table :=
  if valid b g then (memo b (g.size/3+2) g {}).1 else none

/-- Seam darts 0,1,2 on the original layer go from bottom to top and
3,4,5 go back on the reflection. -/
def plugSix (q part : Graph) (outPorts : Nat) : Option (Graph×Nat) := do
  let old:=6+outPorts
  let size:=q.size+part.size
  let interior:=size-12
  let first:=fun i=>if i<6 then interior+i else outPorts+(i-6)
  let second:=fun i=>if i<6 then interior+6+i else
    if i<old then i-6 else outPorts+(q.size-6)+(i-old)
  let mut both:=Array.replicate size size
  for i in [:q.size] do both:=both.set! (first i) (first (mate q i))
  for i in [:part.size] do both:=both.set! (second i) (second (mate part i))
  let pairs:=(List.range 6).map (fun i=>(interior+i,interior+6+i))
  let (new,loops)←splice both pairs (pairs.flatMap (fun (a,b)=>[a,b]))
  return (new.extract 0 interior,loops)

def cap (c : Chart) : Option Table := do reduce (numPorts c) (←doubled c)
def advance (c : Chart) (i : Fin 6) : Option Table := do
  let part←doubled c
  let n:=if c.east.isSome then 6 else 0
  let (g,loops)←plugSix basis[i.val]! part n
  return circles (←reduce n g) loops

end MuThree.StripSix
