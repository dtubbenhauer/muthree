import MuThree.Strip

/-! §6A. Ribbon faces of the raw strip, directly from the three spider programs.
A chart terminal is a cut edge, so it has no cyclic turn inside the chart.
Corners retain both their local vertex and the direction of traversal. -/
namespace MuThree.Strip.RawGeometry
open WebMu

structure Chart where
  arities : List Nat := []
  starts : List Nat := []
  vertex : List Nat := []
  turn : List Nat := []
  mate : List Nat := []
  frontier : List Nat := []
deriving Repr, Inhabited

def newVertex (g : Chart) (d : Nat) : Chart :=
  let a := g.mate.length
  {g with arities := g.arities++[d], starts := g.starts++[a],
          vertex := g.vertex++List.replicate d g.arities.length,
          turn := g.turn++(List.range d).map (fun i => a+(i+1)%d),
          mate := g.mate++List.replicate d 0}

def join (g : Chart) (u v : Nat) : Chart :=
  {g with mate := (g.mate.set u v).set v u}

def splice (g : Chart) (i consumed : Nat) (fresh : List Nat) : Chart :=
  {g with frontier := g.frontier.take i ++ fresh ++ g.frontier.drop (i+consumed)}

def applyStep (g : Chart) : Step → Chart
  | (.cup,i) => let d := g.mate.length; splice (newVertex g 2) i 0 [d,d+1]
  | (.y,i) => let d := g.mate.length
              splice (join (newVertex g 3) g.frontier[i]! (d+2)) i 1 [d+1,d]
  | (.h,i) => let d := g.mate.length
              let g' := join (newVertex (newVertex g 3) 3) d (d+4)
              splice (join (join g' g.frontier[i]! (d+2)) g.frontier[i+1]! (d+5)) i 2 [d+1,d+3]
  | _ => g

def cap (g : Chart) (u : Nat) : Chart := join (newVertex g 1) u g.mate.length

def compile (ins : Nat) (word : List Step) : Chart :=
  let begin := (List.range ins).foldl (fun g _ => newVertex g 1) {}
  let done := word.reverse.foldl applyStep {begin with frontier := List.range ins}
  done.frontier.foldl cap done

inductive Piece | S | M | E deriving Repr, DecidableEq, Inhabited
def graph : Piece → Chart
  | .S => compile 3 prefixProgram
  | .M => compile 3 blockSteps
  | .E => compile 0 tailSteps

def terminals (g : Chart) := (List.range g.vertex.length).filter fun d => g.arities[g.vertex[d]!]! == 1

/-- At a terminal the walk ends. In a closed walk it stops on first return. -/
def trace (g : Chart) (start : Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,x =>
    let e := g.mate[x]!
    let y := g.turn[e]!
    if g.arities[g.vertex[e]!]! == 1 then [x,e]
    else if y == start then [x]
    else x :: trace g start n y

def walk (g : Chart) (x : Nat) := trace g x (g.mate.length+1) x

def boundedDarts (g : Chart) :=
  (List.range g.vertex.length).filter fun d => (walk g d).all fun e => g.arities[g.vertex[e]!]! != 1

def seeds (g : Chart) := (boundedDarts g).filter fun d => (walk g d).min? == some d

def trivalent (g : Chart) (w : List Nat) := w.filter fun d => g.arities[g.vertex[d]!]! == 3

def routes (g : Chart) := (terminals g).map fun d =>
  let w := walk g d
  ((terminals g).idxOf w.getLast!, (trivalent g w).length)

def faces (p : Piece) := (seeds (graph p)).map (walk (graph p))
def route (p : Piece) (i : Nat) := walk (graph p) (terminals (graph p))[i]!


def turnTo (g : Chart) (x : Nat) := g.turn[g.mate[x]!]!
def cyclicConsistent (g : Chart) (l : List Nat) :=
  (l.zip <| l.drop 1 ++ l.take 1).all fun (x,y) => turnTo g x == y

def chartCheck (p : Piece) : Bool :=
  let g := graph p
  let legs := terminals g
  let paths := legs.map (walk g)
  let seen := ((faces p)++paths.map List.dropLast).flatten
  let localEdges := List.range g.mate.length
  localEdges.all (fun i=>g.mate[i]! < g.mate.length && g.mate[g.mate[i]!]! == i) &&
    (seen.mergeSort (·≤·) == localEdges) &&
    (faces p).all (fun l => cyclicConsistent g l && (trivalent g l).length == 6) &&
    (paths.zip legs).all (fun (l,d) =>
      l.head? == some d && legs.contains l.getLast! &&
      ((l.zip (l.drop 1)).all (fun (x,y) => turnTo g x == y)) &&
      (l.drop 1).dropLast.all (fun x => !(legs.contains x)))

theorem chart_audit : ∀ p, chartCheck p = true := by intro p; cases p <;> native_decide

def blocks (k j : Nat) : Piece := if j=0 then .S else if j=k+1 then .E else .M
def outStart : Piece → Nat | .E => 0 | _ => 3
def exitPort (p : Piece) (i : Nat) := (routes (graph p))[i]!.1
/-- Continuation of a physical face across the three ordered wires of a seam. -/
def resume (k j i : Nat) : Option (Nat × Nat) :=
  let e := exitPort (blocks k j) i
  if j < k+1 ∧ e<3 then some (j+1,outStart (blocks k (j+1))+e)
  else if 0<j ∧ outStart (blocks k j) ≤ e ∧ e<outStart (blocks k j)+3 then
    some (j-1,e-outStart (blocks k j))
  else none

/-- A directed path of the chart reaches the exterior after finitely many cuts. -/
inductive Escapes (k : Nat) : Nat → Nat → Prop
  | stop {j i} : resume k j i=none → Escapes k j i
  | step {j i l a} : resume k j i=some (l,a) → Escapes k l a → Escapes k j i

theorem left_type {k j : Nat} (hj : j<k+1) : blocks k j=.S ∨ blocks k j=.M := by
  unfold blocks; split <;> simp_all <;> omega

theorem right_type {k j : Nat} (_hj : j<k+1) : blocks k (j+1)=.E ∨ blocks k (j+1)=.M := by
  by_cases h : j=k <;> simp_all [blocks]

private theorem left_exit : ∀ p, p=.S ∨ p=.M → ∀ i : Fin 3,
    exitPort p i=(if i.val=2 then 14 else i.val+1) := by intro p; cases p <;> native_decide
private theorem right_exit : ∀ p, p=.M ∨ p=.E → ∀ i : Fin 3,
    exitPort p (outStart p+i.val+1)=(outStart p+i.val) := by intro p; cases p <;> native_decide

/-- Every glued seam contributes two actual two-chart closed orbits. -/
theorem seam_returns {k j t : Nat} (hj : j<k+1) (ht : t<2) :
    resume k j t=some (j+1,outStart (blocks k (j+1))+t+1) ∧
    resume k (j+1) (outStart (blocks k (j+1))+t+1)=some (j,t) := by
  have le := left_exit _ (left_type hj) ⟨t,by omega⟩
  have r := right_type hj
  have ri := right_exit _ r.symm ⟨t,by omega⟩
  simp only at le ri
  constructor
  · simp [resume,le,show t≠2 by omega,show t+1<3 by omega,hj,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  · unfold resume
    rw [ri]
    by_cases eq : j=k
    · subst k
      have h : blocks j (j+1)=.E := by simp [blocks]
      simp [h,outStart,show t<3 by omega]
    · have h : blocks k (j+1)=.M := by simp [blocks,eq]
      simp [h,outStart,show ¬ 3+t<3 by omega,show 3+t<3+3 by omega]

private theorem zero_exit (p : Piece) : exitPort p (outStart p)=(if p=.E then 8 else 0) := by
  cases p <;> native_decide
def ports : Piece → Nat | .E => 9 | _ => 15
theorem ports_eq (p : Piece) : (terminals (graph p)).length=ports p := by cases p <;> native_decide

private theorem ext_bounds (p : Piece) :
    ∀i : Fin (ports p), (match p with | .S => 4 | .M => 7 | .E => 4)≤i.val →
    (match p with | .S => 3 | .M => 6 | .E => 3)≤exitPort p i := by
  cases p <;> native_decide

theorem zero_escapes {k j : Nat} (bound : j≤k+1) :
    Escapes k j (outStart (blocks k j)) := by
  by_cases e : j=k+1
  · subst j
    apply Escapes.stop
    have hx : exitPort .E 0=8 := by native_decide
    simp [resume,blocks,outStart,hx]
  · have hj : j<k+1 := by omega
    have tp := left_type hj
    have ne : blocks k j ≠ .E := by rcases tp with h|h <;> simp [h]
    apply Escapes.step (l:=j+1) (a:=outStart (blocks k (j+1)))
    · simp [resume,zero_exit,ne,hj]
    · exact zero_escapes (by omega)
termination_by k+1-j

theorem two_escapes {k j : Nat} (hj : j<k+1) : Escapes k j 2 := by
  have hx := left_exit _ (left_type hj) (2:Fin 3)
  change exitPort (blocks k j) 2=14 at hx
  apply Escapes.stop
  unfold resume
  rw [hx]
  rcases left_type hj with h|h <;> simp [h,outStart]

def SeamPath (k j i : Nat) : Prop :=
  (j<k+1 ∧ i<2) ∨ (0<j ∧ ∃t<2, i=outStart (blocks k j)+t+1)

/-- A non-seam path goes to the exterior. The external arc along port zero
can traverse the entire strip; the finite-chart check alone does not cover it. -/
theorem classify_routes {k j i : Nat} (hj : j≤k+1) (hi : i<ports (blocks k j)) :
    SeamPath k j i ∨ Escapes k j i := by
  by_cases h0 : j=0
  · subst j
    have h : blocks k 0=.S := by simp [blocks]
    simp [h,ports] at hi
    by_cases t : i<2
    · exact .inl (.inl ⟨by omega,t⟩)
    right
    by_cases a : i=2
    · subst i; exact two_escapes (by omega)
    by_cases b : i=3
    · subst i; simpa [h,outStart] using (zero_escapes hj)
    have v := ext_bounds .S ⟨i,hi⟩ (by change 4≤i; omega)
    change 3≤exitPort .S i at v
    exact Escapes.stop (by simp [resume,h,show ¬exitPort .S i<3 by omega])
  by_cases e : j=k+1
  · subst j
    have h : blocks k (k+1)=.E := by simp [blocks]
    simp [h,ports] at hi
    rcases Nat.lt_or_ge i 3 with small|large
    · by_cases z : i=0
      · subst i; right; simpa [h,outStart] using (zero_escapes hj)
      · left; right; exact ⟨by omega,i-1,by omega,by simp [h,outStart]; omega⟩
    right
    by_cases a : i=3
    · subst i
      have v : exitPort .E 3=2 := by native_decide
      exact Escapes.step (by simp [resume,h,v,outStart]) (two_escapes (j:=k) (by omega))
    have v := ext_bounds .E ⟨i,hi⟩ (by change 4≤i; omega)
    change 3≤exitPort .E i at v
    exact Escapes.stop (by simp [resume,h,outStart,show ¬exitPort .E i<3 by omega])
  have hj' : j<k+1 := by omega
  have h : blocks k j=.M := by simp [blocks,h0,e]
  simp [h,ports] at hi
  by_cases t : i<2
  · exact .inl (.inl ⟨hj',t⟩)
  by_cases a : i=2
  · subst i; exact .inr (two_escapes hj')
  by_cases b : i=3
  · subst i; right; simpa [h,outStart] using (zero_escapes hj)
  by_cases c : i<6
  · left;right;exact ⟨by omega,i-4,by omega,by simp [h,outStart]; omega⟩
  right
  by_cases eq : i=6
  · subst i
    have hx : exitPort .M 6=5 := by native_decide
    apply Escapes.step (l:=j-1) (a:=2)
    · simp [resume,h,hx,outStart,show 0<j by omega]
    · exact two_escapes (by omega)
  have v := ext_bounds .M ⟨i,hi⟩ (by change 7≤i;omega)
  change 6≤exitPort .M i at v
  exact Escapes.stop (by simp [resume,h,outStart,show ¬exitPort .M i<3 by omega,show ¬exitPort .M i<6 by omega])

def coreRim (p : Piece) := ([0,2,3,4].map fun i => (faces p)[i]!)++[route p 0,route p 1]
def previousRim (p : Piece) := [route p (outStart p+1),route p (outStart p+2)]
def innerEdges (p : Piece) (w w' : List Nat) :=
  let g := graph p
  w.countP fun d => (g.arities[g.vertex[d]!]! != 1) &&
    (g.arities[g.vertex[g.mate[d]!]!]! != 1) && w'.contains g.mate[d]!
def vertexNames (p : Piece) (w : List Nat) :=
  (trivalent (graph p) w).map fun d => (graph p).vertex[d]!

def pieces (k : Nat) : List Piece := [.S] ++ List.replicate k .M ++ [.E]
theorem sum_pieces (f : Piece → Nat) (k : Nat) :
    ((pieces k).map f).sum=f .S+k*f .M+f .E := by
  suffices h : ((List.replicate k (f .M))++[f .E]).sum=k*f .M+f .E by
    simpa [pieces,List.map_replicate,Nat.add_assoc] using congrArg (fun x=>f .S+x) h
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ,Nat.succ_mul,ih];omega

theorem census (k : Nat) :
    (((pieces k).map (fun p=>(faces p).length)).sum+2*(k+1)=8*k+7) ∧
    (((pieces k).map (fun p=>(graph p).arities.count 3)).sum=25*k+30) ∧
    (((pieces k).map (fun p=>(terminals (graph p)).length)).sum-6*(k+1)=9*k+18) := by
  rw [sum_pieces,sum_pieces,sum_pieces]
  have fs : (faces .S).length=5 ∧ (faces .M).length=6 ∧ (faces .E).length=0 := by native_decide
  have ns : (graph .S).arities.count 3=23 ∧ (graph .M).arities.count 3=25 ∧ (graph .E).arities.count 3=7 := by native_decide
  simp only [fs.1,fs.2.1,fs.2.2,ns.1,ns.2.1,ns.2.2,ports_eq,ports]
  omega

/-- A split facial cycle encounters three distinct trivalent vertices in
each fragment. Vertices in the two physical charts have different block tags. -/
theorem seam_hexagons {k j t : Nat} (hj : j<k+1) (ht : t<2) :
    let a := blocks k j
    let b := blocks k (j+1)
    let l := vertexNames a (route a t)
    let r := vertexNames b (route b (outStart b+t+1))
    l.length=3 ∧ r.length=3 ∧ l.Nodup ∧ r.Nodup := by
  have localCheck (a b : Piece) : (a=.S ∨ a=.M) → (b=.M ∨ b=.E) → ∀i:Fin 2,
      let l := vertexNames a (route a i)
      let r := vertexNames b (route b (outStart b+i.val+1))
      l.length=3 ∧ r.length=3 ∧ l.Nodup ∧ r.Nodup := by
    cases a <;> cases b <;> native_decide
  exact localCheck _ _ (left_type hj) (right_type hj).symm ⟨t,ht⟩

def seamEdge (p : Piece) (r s : List Nat) : Nat :=
  let cuts := (terminals (graph p)).take 3
  cuts.countP fun d => r.contains d && s.contains (graph p).mate[d]! ||
                         s.contains d && r.contains (graph p).mate[d]!
/-- Each of the three original joining edges is counted once. Terminal
darts in a chart's walk are removed at the far end, so a traversal's
first terminal marks the starting direction and its mate the reverse. -/
def petalEdges (p q : Piece) (i j : Nat) : Nat :=
  let a := (coreRim p)[i]!
  let b := (coreRim p)[j]!
  innerEdges p a b + (if 4≤i ∧ 4≤j then innerEdges q
    ((previousRim q)[i-4]!) ((previousRim q)[j-4]!) else 0) +
    seamEdge p a.dropLast b.dropLast

def hexRing : List (List Nat) :=
  [[0,0,1,0,1,0],[0,0,0,1,0,1],[1,0,0,1,0,0],
   [0,1,1,0,0,0],[1,0,0,0,0,1],[0,1,0,0,1,0]]

/-- The center sees each of the six petals once. The induced petal
incidence matrix is the six-cycle, with the last edge on the sewn cut. -/
theorem actual_flower {k j : Nat} (hj : j<k+1) :
    let p := blocks k j
    let q := blocks k (j+1)
    ((coreRim p).map (innerEdges p ((faces p)[1]!)))=[1,1,1,1,1,1] ∧
    ((List.range 6).map (fun i=>(List.range 6).map (petalEdges p q i)))=hexRing := by
  have h (p q : Piece) : (p=.S ∨ p=.M) → (q=.M ∨ q=.E) →
      ((coreRim p).map (innerEdges p ((faces p)[1]!)))=[1,1,1,1,1,1] ∧
      ((List.range 6).map (fun i=>(List.range 6).map (petalEdges p q i)))=hexRing := by
    cases p <;> cases q <;> native_decide
  exact h _ _ (left_type hj) (right_type hj).symm

def rawRim (k j l : Nat) :=
  if l=j then coreRim (blocks k l)
  else if l=j+1 then previousRim (blocks k l)
  else []

/-- The only common chart of consecutive rings is the intervening M.
Exactly one of its genuine edges has a petal of each ring on its sides. -/
theorem consecutive_rings {k j : Nat} (hj : j<k) :
    ((rawRim k j (j+1)).map fun w=>
      (rawRim k (j+1) (j+1)).map (innerEdges (blocks k (j+1)) w))=
      [[1,0,0,0,0,0],[0,0,0,0,0,0]] := by
  have h : blocks k (j+1)=.M := by simp [blocks,show j≠k by omega]
  have computed : ((previousRim .M).map fun w => (coreRim .M).map (innerEdges .M w))=
      [[1,0,0,0,0,0],[0,0,0,0,0,0]] := by native_decide
  simpa [rawRim,h] using computed

theorem separated_rings (k j j' l : Nat) (sep : j+2≤j') :
    rawRim k j l=[] ∨ rawRim k j' l=[] := by
  by_cases h : l=j ∨ l=j+1
  · right
    simp [rawRim,show l≠j' by omega,show l≠j'+1 by omega]
  · left
    simp [rawRim,show l≠j by omega,show l≠j+1 by omega]

/-- The positive petals k,k-2,…, in increasing order. -/
def chosen (k : Nat) := (List.range ((k+1)/2)).map fun i=>2*i+1+(k+1)%2
theorem chosen_count (k : Nat) : (chosen k).length=(k+1)/2 := by simp [chosen]
theorem chosen_positive {k j : Nat} (h : j∈chosen k) :
    0<j ∧ j≤k ∧ j%2=k%2 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have := List.mem_range.mp hi
  omega
theorem chosen_separate {k i j : Nat} (hi : i∈chosen k) (hj : j∈chosen k) (lt : i<j) (l : Nat) :
    rawRim k i l=[] ∨ rawRim k j l=[] :=
  separated_rings _ _ _ _ (by have := chosen_positive hi; have := chosen_positive hj; omega)

end MuThree.Strip.RawGeometry
