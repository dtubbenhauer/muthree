import MuThree.OrdinaryMixedPanels
import MuThree.Prisms

/-! Skein derivations with a single outgoing three-port tripod. At the
end of a derivation the complete port-fixed cyclic dart list must equal
the tripod, or the empty closed web. All branches, including detached
circles and both square smoothings, are checked. -/
namespace MuThree.TripodReduction
open MuThree.Double.Diagram WebMu WebMu.Laurent Prisms

def tripA : Graph := #[3,4,5,0,1,2]
def tripB : Graph := #[3,5,4,0,2,1]

def form (b : Nat) (t : Graph) := if b=0 then (#[]:Graph) else t

def unitLeaf (b : Nat) (t g : Graph) := terminal b g=some (form b t)
instance (b) (t g) : Decidable (unitLeaf b t g) := inferInstanceAs (Decidable (_=_))

def circles (p : Laurent) (k : Nat) := mul (pow three k) p

def process (b : Nat) (t : Graph) : Nat→Graph→Option Laurent
  | 0,_=>none
  | k+1,g=>do
    match chooseFace b g with
    | none=>if unitLeaf b t g then return one else failure
    | some f=>
      let (a,i)←smooth b g f false
      let v:=circles (←process b t k a) i
      if f.length=2 then return mul two v else
        if f.length=4 then
          let (c,j)←smooth b g f true
          return add v (circles (←process b t k c) j)
        else failure

def reduce (b : Nat) (t g : Graph) := if valid b g then process b t (g.size/3+2) g else none

inductive Derive (b : Nat) (t : Graph) : Graph→Laurent→Prop
  | terminal {g} : chooseFace b g=none → unitLeaf b t g → Derive b t g one
  | digon {f g a i u} : chooseFace b g=some f → f.length=2 → smooth b g f false=some (a,i) →
      Derive b t a u → Derive b t g (mul two (circles u i))
  | square {f g a i c j u v} : chooseFace b g=some f → f.length=4 →
      smooth b g f false=some (a,i) → smooth b g f true=some (c,j) → Derive b t a u → Derive b t c v →
      Derive b t g (add (circles u i) (circles v j))

theorem process_sound {b t k g p} (done_ : process b t k g=some p) : Derive b t g p := by
  induction k generalizing g p with
  | zero=>contradiction
  | succ k ih=>
    cases look:chooseFace b g with
    | none=>
      by_cases yes:unitLeaf b t g
      · simpa [process,look,yes] using ((show one=p by simpa [process,look,yes] using done_) ▸ Derive.terminal look yes)
      · simp [process,look,yes] at done_
    | some f=>
      cases first:smooth b g f false with
      | none=>simp [process,look,first] at done_
      | some pair=>
        obtain ⟨a,i⟩:=pair
        cases left:process b t k a with
        | none=>simp [process,look,first,left] at done_
        | some u=>
          by_cases dig:f.length=2
          · have eq:mul two (circles u i)=p:=by simpa [process,look,first,left,dig] using done_
            exact eq ▸ Derive.digon look dig first (ih left)
          · by_cases sq:f.length=4
            · cases second:smooth b g f true with
              | none=>simp [process,look,first,left,dig,sq,second] at done_
              | some pair=>
                obtain ⟨c,j⟩:=pair
                cases right:process b t k c with
                | none=>simp [process,look,first,left,dig,sq,second,right] at done_
                | some v=>
                  have eq:add (circles u i) (circles v j)=p:=by simpa [process,look,first,left,dig,sq,second,right] using done_
                  exact eq ▸ Derive.square look sq first second (ih left) (ih right)
            · simp [process,look,first,left,dig,sq] at done_

theorem reduce_sound {b t g p} (h : reduce b t g=some p) : Derive b t g p := by
  cases gate:valid b g <;> simp [reduce,gate] at h
  exact process_sound h

/-- Adjoin the three-port west tripod to a piece: the three west darts
become the three actual cyclic darts of the new tripod vertex. The new
numbering keeps all surviving interior triples in their original order. -/
def capWest (westTrip : Graph) (f : StripAxial.Frame) : Graph := Id.run do
  let n:=f.graph.size
  let ren:=fun i=> if i<3 then f.east+(mate westTrip i-3) else if i<f.bound then i-3 else i
  let mut g:=Array.replicate n n
  for i in [:n] do g:=g.set! (ren i) (ren (mate f.graph i))
  return g

end MuThree.TripodReduction
