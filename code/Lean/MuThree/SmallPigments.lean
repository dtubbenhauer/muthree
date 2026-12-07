import MuThree.RedPigmentMovie
import MuThree.SmallPairings

/-! Compute the pigments and the long/short landings directly from the
dart arrays of both small webs. A red contact is a physical edge with
a selected face on both sides. An oriented face side between consecutive
gray attachment vertices is precisely its contact-free short side. -/
namespace MuThree.SmallWebs.PigmentGeometry
open MuThree.Double.Diagram RedGrading Pigments RedPigmentMovie
open BinaryGeometry.FoamColors (primary)

structure Edge where
  dart : Nat
  first : Nat
  second : Nat
  deriving DecidableEq, Repr, Inhabited

def edges (w : Web) : List Edge := (List.range w.g.size).filterMap fun d=> do
  let j:=mate w.g d
  guard (d<j)
  let i←contact w d
  let k←contact w j
  return ⟨d,i,k⟩

def bounds (w : Web) := (edges w).all (fun e=>decide (e.first<(red w).length ∧ e.second<(red w).length))

def graph (w : Web) (bb : bounds w=true) : RedGrading.Graph where
  v:=(red w).length
  e:=(edges w).length
  ends k:=let e:=(edges w)[k.val];let h:=of_decide_eq_true (List.all_eq_true.mp bb e (List.getElem_mem k.isLt));
           (⟨e.first,h.1⟩,⟨e.second,h.2⟩)
  half i:=(red w)[i.val].length/2

def grayAt (w : Web) (d : Nat) := !covered w (rot w.b d)
def shortSide (w : Web) (d : Nat) := grayAt w d && grayAt w (advance w d)

def pigment (w : Web) (colors : Array Bool) (d : Nat) : Root :=
  let j := mate w.g d
  match contact w d,contact w j with
  | some i,none => primary (if shortSide w d then !colors[i]! else colors[i]!)
  | none,some i => primary (if shortSide w j then !colors[i]! else colors[i]!)
  | _,_ => .zeta

def readLanding (w : Web) (index : Fin (edges w).length) (b : Bool) :=
  let d:=(edges w)[index.val].dart
  shortSide w (if b then mate w.g d else d)

def painted (w : Web) (colors : Array Bool) :=
  (List.range w.g.size).all (fun d=>
    let y:=mate w.g d
    let col:=pigment w colors
    col d==col y && (if d<w.b then col d==.zeta else
      decide ([col d,col (rot w.b d),col (rot w.b (rot w.b d))].Nodup))) &&
  (edges w).all (fun e=> let d:=e.dart;let j:=mate w.g d;let col:=pigment w colors
    col d==.zeta && col (rot w.b (rot w.b d))==primary colors[e.first]! && col (rot w.b j)==primary colors[e.first]! &&
    col (rot w.b d)==primary colors[e.second]! && col (rot w.b (rot w.b j))==primary colors[e.second]!) &&
  (red w).all (fun f=> let gs:=gray w f; let short:=f.filter (shortSide w)
    (gs.isEmpty && short.isEmpty) || (gs.length==2 && short.length==1)) &&
  ((edges w).map (fun e=>(e.first,e.second))==bonds w) &&
  (List.range w.b).all (fun d=> w.b>matching w d && matching w (matching w d)==d && matching w d != d)

def flowerPaint : Array Bool := #[false,true,true,false,false,true]
def thetaPaint : Array Bool := #[false,false,true,true,true,false,true,false,false,true]

set_option maxRecDepth 12000 in
theorem finite_paints : painted flower flowerPaint=true ∧ painted theta thetaPaint=true ∧ bounds flower=true ∧ bounds theta=true := by native_decide

/-- The numerical orientation is just a witness of exactness. Each edge
and each prescribed level is read from the actual selected face list. -/
def witness (w : Web) (G : RedGrading.Graph) (e : Fin G.e) := !(orientations w).head!.testBit e.val

def cert (w : Web) (cols : Array Bool) (bb : bounds w=true) : Bool :=
  let G:=graph w bb
  decide ((∀v : Fin G.v, degree G v≤G.half v ∧ grayPairs G v≤1 ∧ grayPairs G v=(gray w (red w)[v.val]!).length/2) ∧
    (∀e : Fin G.e, cols[(G.ends e).1.val]!≠cols[(G.ends e).2.val]! ∧ ∀b : Bool,readLanding w e b=false) ∧
    fitting G (witness w G)=true ∧ total G (witness w G)=0 ∧ w.b%2=0)

set_option maxRecDepth 12000 in
theorem finite_sites : cert flower flowerPaint finite_paints.2.2.1=true ∧ cert theta thetaPaint finite_paints.2.2.2=true := by native_decide

def drawing (w : Web) (cols : Array Bool) (bb : bounds w=true) (ok : cert w cols bb=true) : Drawing (graph w bb) := by
  have h:=of_decide_eq_true ok
  exact {
    paired := fun v=>(h.1 v).1
    circleOrDigon := fun v=>(h.1 v).2.1
    exact := ⟨witness w _,h.2.2.1,h.2.2.2.1⟩
    bipart := fun v=>cols[v.val]!
    opposite := fun e=>(h.2.1 e).1
    shortLanding := readLanding w
    noContact := fun e=>(h.2.1 e).2
    arcs := w.b/2 }

def flowerDrawing := drawing flower flowerPaint finite_paints.2.2.1 finite_sites.1
def thetaDrawing := drawing theta thetaPaint finite_paints.2.2.2 finite_sites.2

end MuThree.SmallWebs.PigmentGeometry
