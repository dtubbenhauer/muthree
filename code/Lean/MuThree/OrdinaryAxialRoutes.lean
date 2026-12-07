import MuThree.OrdinaryAxialGraph

/-! The explicit subdivision from the induced red subgraph of the honeycomb
to the ordinary ladder in §3B. A path is traversed in the designated
positive direction, top to bottom or left to right. -/
namespace MuThree.Ladder.Axial

inductive Lane
  | leftDirect | leftOuter | rightDirect | rightOuter | across (c : Int) | top (c : Int) | bottom (c : Int)
  deriving DecidableEq

def laneValid (n : Int) : Lane→Prop
  | .across c => 1<c ∧ c<n-1
  | .top c | .bottom c => 1≤c ∧ c<n-1
  | _ => True

abbrev Step := Edge×Bool

def pieces (n : Int) : Lane→List Step
  | .leftDirect => [(.rung 1,true)]
  | .leftOuter => [(.topOut 0,false),(.topIn 0,false),(.rung 0,true),(.bottomIn 0,true),(.bottomOut 0,true)]
  | .rightDirect => [(.rung (n-1),true)]
  | .rightOuter => [(.topIn (n-1),true),(.topOut (n-1),true),(.rung n,true),(.bottomOut (n-1),false),(.bottomIn (n-1),false)]
  | .across c => [(.rung c,true)]
  | .top c => [(.topIn c,true),(.topOut c,true)]
  | .bottom c => [(.bottomIn c,true),(.bottomOut c,true)]

def owner (n : Int) : Edge→Lane
  | .rung c => if c=0 then .leftOuter else if c=1 then .leftDirect else if c=n then .rightOuter else if c=n-1 then .rightDirect else .across c
  | .topIn i | .topOut i => if i=0 then .leftOuter else if i=n-1 then .rightOuter else .top i
  | .bottomIn i | .bottomOut i => if i=0 then .leftOuter else if i=n-1 then .rightOuter else .bottom i

def positive (n : Int) : Edge→Bool
  | .topIn i | .topOut i => decide (i≠0)
  | .bottomIn i | .bottomOut i => decide (i≠n-1)
  | .rung _ => true

theorem owner_valid {n : Nat} (big : 3≤n) (e : Edge) (ok : edgeValid n e) : laneValid n (owner n e) := by
  cases e <;> simp [edgeValid] at ok <;> simp [owner] <;> (repeat' split) <;> simp [laneValid] <;> omega

/-- Every elementary directed honeycomb edge belongs to precisely one
listed route, in the indicated reference direction. -/
theorem pieces_partition {n : Nat} (big : 3≤n) (l : Lane) (v : laneValid n l) (s : Step) :
    s∈pieces n l ↔ edgeValid n s.1 ∧ owner n s.1=l ∧ s.2=positive n s.1 := by
  obtain ⟨e,d⟩ := s
  cases l <;> cases e <;> simp [laneValid] at v <;>
    simp [pieces,owner,positive,edgeValid,Prod.mk.injEq] <;> (repeat' split) <;> simp_all <;> try omega
  all_goals rename_i i _;by_cases h : i=0 <;> simp_all <;> omega

def directed (s : Step) := if s.2 then ends s.1 else (ends s.1).swap

def endpoints (n : Int) : Lane→Place×Place
  | .leftDirect | .leftOuter => (.top 1,.bottom 1)
  | .rightDirect | .rightOuter => (.top (n-1),.bottom (n-1))
  | .across c => (.top c,.bottom c)
  | .top c => (.top c,.top (c+1))
  | .bottom c => (.bottom c,.bottom (c+1))

def Connects (a b : Place) : List Step→Prop
  | [] => a=b
  | e::es => (directed e).1=a ∧ Connects (directed e).2 b es

theorem routes_connect (n : Int) (l : Lane) :
    Connects (endpoints n l).1 (endpoints n l).2 (pieces n l) := by
  cases l <;> simp [Connects,directed,ends,pieces,endpoints]

/-- Outdegree one at the shared vertex forces two successive elementary
edge signs to agree, in the two path reference directions. -/
theorem bivalent_forces (incoming outgoing : Bool) :
    Graph.bit (!incoming)+Graph.bit outgoing=1 ↔ incoming=outgoing := by
  cases incoming <;> cases outgoing <;> decide

def adjusted (f : Edge→Bool) (s : Step) := f s.1 == s.2

def Bivalent (f : Edge→Bool) : List Step→Prop
  | s::t::rest => Graph.bit (!(adjusted f s))+Graph.bit (adjusted f t)=1 ∧ Bivalent f (t::rest)
  | _ => True

theorem bivalent_constant (f : Edge→Bool) (s : Step) (rest : List Step) :
    Bivalent f (s::rest) ↔ ∀t∈rest, adjusted f t=adjusted f s := by
  induction rest generalizing s with
  | nil => simp [Bivalent]
  | cons t rest ih =>
    change (_ ∧ Bivalent f (t::rest)) ↔ _
    rw [bivalent_forces,ih]
    simp only [List.mem_cons,forall_eq_or_imp]
    constructor
    · rintro ⟨eq,h⟩
      exact ⟨eq.symm,fun v hv=> (h v hv).trans eq.symm⟩
    · rintro ⟨eq,h⟩
      exact ⟨eq.symm,fun v hv=>(h v hv).trans eq.symm⟩

def firstStep (n : Int) : Lane→Step
  | .leftDirect => (.rung 1,true)
  | .leftOuter => (.topOut 0,false)
  | .rightDirect => (.rung (n-1),true)
  | .rightOuter => (.topIn (n-1),true)
  | .across c => (.rung c,true)
  | .top c => (.topIn c,true)
  | .bottom c => (.bottomIn c,true)

private theorem starts (n : Int) (l : Lane) : ∃t, pieces n l=firstStep n l::t := by cases l <;> exact ⟨_,rfl⟩

def contract (n : Int) (f : Edge→Bool) (l : Lane) := adjusted f (firstStep n l)
def expand (n : Int) (a : Lane→Bool) (e : Edge) := a (owner n e) == positive n e

theorem expand_contract {n : Nat} (big : 3≤n) (f : Edge→Bool)
    (fit : ∀l, laneValid n l → Bivalent f (pieces n l)) (e : Edge) (ok : edgeValid n e) :
    expand n (contract n f) e = f e := by
  let l := owner n e
  let s : Step := (e,positive n e)
  have v := owner_valid big e ok
  have member := (pieces_partition big l v s).mpr ⟨ok,rfl,rfl⟩
  obtain ⟨t,path⟩ := starts n l
  have same := fit l v
  rw [path,bivalent_constant] at same
  rw [path,List.mem_cons] at member
  have eq : adjusted f s=contract n f l := by
    rcases member with h|h
    · exact congrArg (adjusted f) h
    · exact same s h
  change (contract n f l == positive n e)=f e
  rw [←eq]
  change ((f e == positive n e) == positive n e) = f e
  cases f e <;> cases positive n e <;> rfl

private theorem expanded_step {n : Nat} (big : 3≤n) (a : Lane→Bool) (l : Lane)
    (v : laneValid n l) {s : Step} (mem : s∈pieces n l) : adjusted (expand n a) s=a l := by
  obtain ⟨_,h,d⟩ := (pieces_partition big l v s).mp mem
  simp only [adjusted,expand,h,d]
  cases a l <;> cases positive n s.1 <;> rfl

theorem contracted_expansion {n : Nat} (big : 3≤n) (a : Lane→Bool) (l : Lane) (v : laneValid n l) :
    contract n (expand n a) l=a l ∧ Bivalent (expand n a) (pieces n l) := by
  obtain ⟨t,h⟩ := starts n l
  have first := expanded_step big a l v (s:=firstStep n l) (by simp [h])
  refine ⟨first,?_⟩
  rw [h,bivalent_constant]
  exact fun s hs => (expanded_step big a l v (by rw [h];exact List.mem_cons_of_mem _ hs)).trans first.symm

end MuThree.Ladder.Axial
