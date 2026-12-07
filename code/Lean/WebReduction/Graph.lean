import Std

/-! Rotation-system implementation of the three integral A₂ bracket
relations (Appendix CD). A dart is absent precisely when its mate is
the sentinel equal to the array size. The surgery leaves surviving
dart names in place. The terminal comparison verifies bijectivity,
every edge reversal, cyclic order, and the individually named ports. -/
namespace MuThree.Double.Diagram
abbrev Graph := Array Nat

def rot (b h : Nat) : Nat :=
  if h<b then h else b+3*((h-b)/3)+(h-b+1)%3

def mate (a : Graph) (i : Nat) := a[i]?.getD a.size

def valid (b : Nat) (a : Graph) : Bool := b≤a.size && (a.size-b)%3==0 &&
  (List.range a.size).all fun i => let j := mate a i
    if j=a.size then b≤i && mate a (rot b i)=a.size
    else j<a.size && mate a j=i && i≠j

/-- The face successor is vertex rotation after crossing an edge. -/
def smallFace (b : Nat) (a : Graph) (start size : Nat) : Option (List Nat) := Id.run do
  let mut face := []
  let mut seen := []
  let mut h := start
  for _ in [:size] do
    if h<b || h≥a.size || mate a h≥a.size then return none
    let vertex := (h-b)/3
    if seen.contains vertex then return none
    face := h::face
    seen := vertex::seen
    h := rot b (mate a h)
  if h=start then return some face.reverse else return none

def chooseFace (b : Nat) (a : Graph) :=
  ([2,4]:List Nat).findSome? fun k =>
    (List.range a.size).findSome? fun h => smallFace b a h k

/-- Smoothing pairs of ports. Their edge mates lead either to surviving
darts or to another port of the same surgery. Count each closed component
once. Failure flags any nonsymmetric incidence data or broken path. -/
def splice (a : Graph) (pairs : List (Nat × Nat)) (remove : List Nat) : Option (Graph × Nat) := do
  let mut out := a
  for h in remove do out := out.set! h a.size
  let bond := pairs ++ pairs.map Prod.swap
  let mut pending := bond.map Prod.fst
  let mut loops := 0
  for h in pending do
    if !pending.contains h then continue
    let mut t := h
    -- Find a port incident to a survivor, if this component has one.
    for _ in [:bond.length+1] do
      let a' := mate a t
      if !(bond.lookup a').isSome then break
      t ← bond.lookup a'
      if t=h then break
    let x := mate a t
    let closed := (bond.lookup x).isSome
    if closed then loops := loops+1
    let mut ended := false
    for _ in [:bond.length+1] do
      let s ← bond.lookup t
      pending := pending.erase t |>.erase s
      let y := mate a s
      if !(bond.lookup y).isSome then
        if closed || y≥a.size || x≥a.size || remove.contains x || remove.contains y then failure
        out := (out.set! x y).set! y x
        ended := true
        break
      t := y
      if closed && !pending.contains t then
        ended := true
        break
    if !ended then failure
  if !pending.isEmpty then failure
  return (out,loops)

def smooth (b : Nat) (a : Graph) (face : List Nat) (other : Bool) : Option (Graph × Nat) := do
  -- h and the edge opposite the preceding face dart occupy two slots.
  -- The remaining dart is rot(h), since h=rot(mate(previous)).
  let ext := face.map (rot b)
  let remove := face.flatMap fun h => [h,rot b h,rot b (rot b h)]
  match ext with
  | [x,y] => splice a [(x,y)] remove
  | [w,x,y,z] => splice a (if other then [(w,z),(x,y)] else [(w,x),(y,z)]) remove
  | _ => none

/-- Produce a candidate boundary-fixed cyclic relabeling, then check it
against the entire graph. Closed components cannot vanish in this test. -/
def terminal (b : Nat) (a : Graph) : Option Graph := do
  let mut ren := Array.replicate a.size a.size
  for h in [:b] do
    ren := ren.set! h h
  let mut next := b
  let mut seen := Array.replicate a.size false
  -- Each processed dart queues at most four additional darts.
  -- Process each port's component before giving the next port a turn.
  for root in [:b] do
    let mut queue := #[root]
    let mut pos := 0
    for _ in [:4*a.size+1] do
      if pos≥queue.size then break
      let h := queue[pos]!
      pos := pos+1
      if seen[h]! then continue
      seen := seen.set! h true
      let j := mate a h
      if j≥a.size then failure
      if ren[j]! = a.size then
        if j<b then failure
        for k in [:3] do
          let s := b+3*((j-b)/3)+(j-b+k)%3
          ren := ren.set! s (next+k)
          queue := queue.push s
        next := next+3
      queue := queue.push j
  let mut out := Array.replicate next next
  for h in [:a.size] do
    let j := mate a h
    if j=a.size then continue
    let h' := ren[h]!
    if h'≥next || j≥a.size || ren[j]!≥next || out[h']!≠next then failure
    if h<b && h'≠h then failure
    if ren[rot b h]! ≠ rot b h' then failure
    out := out.set! h' ren[j]!
  if !valid b out || out.contains next then failure
  return out

/-- A left state has eight exposed ports. Glue in port order to the first
eight darts of an incoming piece by creating temporary paired ports. -/
def plug (state part : Graph) (outPorts : Nat) : Option (Graph × Nat) := do
  let old := 8+outPorts
  let size := state.size+part.size
  let interior := size-16
  let f := fun i => if i<8 then interior+i else outPorts+(i-8)
  let g := fun j => if j<8 then interior+8+j else
    if j<old then j-8 else outPorts+(state.size-8)+(j-old)
  let mut both := Array.replicate size size
  for i in [:state.size] do both := both.set! (f i) (f (mate state i))
  for j in [:part.size] do both := both.set! (g j) (g (mate part j))
  let ports := (List.range 8).map fun i => (interior+i,interior+8+i)
  let (out,k) ← splice both ports (ports.flatMap fun (x,y) => [x,y])
  return (out.extract 0 interior,k)

end MuThree.Double.Diagram
