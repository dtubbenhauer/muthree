import MuThree.StripAllTopData

/-! Assemble the all-top signed web and its matching as genuine typed
spider circuits. Both use the original clockwise order at the lower-left
anchor. All three cut strands are negative from east to west. -/
namespace MuThree.StripMass.Circuits
open WebMu WebMu.Revised WebMu.Revised.Bar

def atom (s : Signs) (i : Nat) (cmd : VertexOp) : Option (Σ t, Circuit s t) := do
  match cmd with
  | .positiveCup | .negativeCup =>
    let a := cmd == .positiveCup
    let t := s.take i ++ [a,!a] ++ s.drop i
    if h : [(.cup,i)].foldlM descendSigns t = some s then return ⟨t,.down s t [(.cup,i)] h⟩ else none
  | _ =>
    let op : Op := match cmd with | .y => .y | .lam => .lam | _ => .sigma
    match h : [((op,i):Step)].foldlM ascendSigns s with
    | none => none
    | some t => return ⟨t,.up s t [(op,i)] h⟩

def run {s : Signs} (f : Σ t, Circuit s t) : List Command → Option (Σ t, Circuit s t)
  | [] => some f
  | (i,op)::ops => do
    let ⟨t,g⟩ ← atom f.1 i op
    run ⟨t,.compose f.2 g⟩ ops

def compile (s t : Signs) (ops : List Command) : Option (Circuit s t) := do
  let ⟨u,f⟩ ← run ⟨s,.identity s⟩ ops
  if h : u=t then return h ▸ f else none

def freeSigns (d : Diagram) :=
  ((d.outputWires.zip d.output).filter (fun (i,_) => i ∈ d.free)).map Prod.snd

def valid (d : Diagram) := (compile d.input d.output d.program).isSome &&
  (compile [] (freeSigns d) d.matching).isSome

theorem all_typed : valid oneData && valid leftData && valid cellData && valid rightData := by native_decide

def web (d : Diagram) := (compile d.input d.output d.program).getD (.zero _ _)
def matching (d : Diagram) := (compile [] (freeSigns d) d.matching).getD (.zero _ _)

def west : Signs := [false,false,false]
def leftTop : Signs := [true,true,false,false,true]
def leftBottom : Signs := [true,false,false]
def midTop : Signs := [true,false,false,true]
def midBottom : Signs := [true,false]
def endSigns := rightData.output

def inside : Nat → Signs
  | 0 => endSigns
  | k+1 => midTop ++ (inside k ++ midBottom)

def boundary (k : Nat) := leftTop ++ (inside k ++ leftBottom)

def insert {s top seam bottom t : Signs} (outer : Circuit s (top ++ (seam ++ bottom)))
    (inner : Circuit seam t) : Circuit s (top ++ (t ++ bottom)) :=
  .compose outer (.tensor (.identity top) (.tensor inner (.identity bottom)))

def signedTail : (k : Nat) → Circuit west (inside k)
  | 0 => web rightData
  | k+1 => insert (top:=midTop) (seam:=west) (bottom:=midBottom) (web cellData) (signedTail k)

def matchingTail : (k : Nat) → Circuit [] (inside k)
  | 0 => matching rightData
  | k+1 => insert (top:=midTop) (seam:=[]) (bottom:=midBottom) (matching cellData) (matchingTail k)

def signed (k : Nat) : Circuit [] (boundary k) :=
  insert (top:=leftTop) (seam:=west) (bottom:=leftBottom) (web leftData) (signedTail k)

def matchSigned (k : Nat) : Circuit [] (boundary k) :=
  insert (top:=leftTop) (seam:=[]) (bottom:=leftBottom) (matching leftData) (matchingTail k)

def forkSigns : Signs → Signs
  | [] => []
  | true::s => true::forkSigns s
  | false::s => true::true::forkSigns s

def fork : (s : Signs) → Circuit s (forkSigns s)
  | [] => .identity []
  | true::s => .tensor (.identity [true]) (fork s)
  | false::s => .tensor (.down [false] [true,true] [(.y,0)] (by decide)) (fork s)

/-- B_n^+=W_n^+−R_n^+, with each negative boundary point forked. -/
def corrected (k : Nat) : Circuit [] (forkSigns (boundary k)) :=
  .compose (.add (signed k) (.neg (matchSigned k))) (fork _)

def correctedSingle : Circuit [] (forkSigns oneData.output) :=
  .compose (.add (web oneData) (.neg (matching oneData))) (fork _)

theorem all_positive (s : Signs) : forkSigns s=positive (forkSigns s).length := by
  induction s with
  | nil => rfl
  | cons a s ih => cases a <;> simp only [forkSigns,List.length_cons,positive,List.replicate_succ] at * <;> congr 1 <;> first | exact ih | congr 1

theorem fork_length_append (s t : Signs) :
    forkSigns (s++t) = forkSigns s ++ forkSigns t := by
  induction s with
  | nil => rfl
  | cons a s ih => cases a <;> simp [forkSigns,ih]

theorem half_inside (k : Nat) : (forkSigns (inside k)).length=15+9*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [inside,fork_length_append,fork_length_append,List.length_append,List.length_append,ih]
    change 6+(15+9*k+3)=15+9*(k+1)
    omega

theorem all_top_size (k : Nat) :
    forkSigns (boundary k)=positive (3*(3*(k+2)+3)) := by
  have h : (forkSigns (boundary k)).length=3*(3*(k+2)+3) := by
    rw [boundary,fork_length_append,fork_length_append,List.length_append,List.length_append,half_inside]
    change 7+(15+9*k+5)=3*(3*(k+2)+3)
    omega
  rw [all_positive,h]

theorem single_size : forkSigns oneData.output=positive 18 := by decide

theorem all_top_bar (R : BarReferences) (k : Nat) :
    R.bar _ (R.interpret (corrected k) R.vacuum)=R.interpret (corrected k) R.vacuum := by
  rw [circuit_natural,R.bar_vacuum]

end MuThree.StripMass.Circuits
