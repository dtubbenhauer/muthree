import MuThree.OrdinaryShortChains
import MuThree.AffineBandPerms
namespace MuThree.Ladder.Graph

/-- Each bit is the actual direction on a rail (true points right), or
on a transverse end route/rung (true points down). The two cap routes
have separate bits. -/
abbrev Port := Bool×Bool
abbrev Cap := Bool×Bool
def bit : Bool→Nat | false=>0 | true=>1
def ports : List Port := [(false,false),(false,true),(true,false),(true,true)]
def mode (x : Bool) : Port := (x,!x)
def caps := ports
def topQuota (m : Bool) := 1+bit m
def bottomQuota (m : Bool) := 1+bit (!m)

def leftOK (m : Bool) (cap : Cap) (out : Port) : Bool :=
  bit cap.1+bit cap.2+bit out.1=topQuota m ∧ bit (!cap.1)+bit (!cap.2)+bit out.2=bottomQuota m

def middleOK (m : Bool) (previous : Port) (down : Bool) (out : Port) : Bool :=
  bit (!previous.1)+bit out.1+bit down=topQuota m ∧ bit (!previous.2)+bit out.2+bit (!down)=bottomQuota m

def rightOK (m : Bool) (previous : Port) (cap : Cap) : Bool :=
  bit (!previous.1)+bit cap.1+bit cap.2=topQuota m ∧ bit (!previous.2)+bit (!cap.1)+bit (!cap.2)=bottomQuota m

def leftChoices (m : Bool) := (caps.flatMap fun x=>ports.map (Prod.mk x)).filter fun (c,q)=>leftOK m c q
def moves (m : Bool) (p : Port) := ([false,true].flatMap fun v=>ports.map (Prod.mk v)).filter fun (v,q)=>middleOK m p v q
def rightChoices (m : Bool) (p : Port) := caps.filter fun c=>rightOK m p c

private theorem port_all (p : Port) : p∈ports := by rcases p with ⟨a,b⟩;cases a <;> cases b <;> decide

private theorem left_all (m) (c : Cap) (p : Port) : (c,p)∈leftChoices m ↔ leftOK m c p := by
  simp [leftChoices,List.mem_flatMap,port_all,caps]
private theorem move_all (m) (p q : Port) (v : Bool) : (v,q)∈moves m p ↔ middleOK m p v q := by
  cases v <;> simp [moves,port_all]
private theorem right_all (m) (p : Port) (c : Cap) : c∈rightChoices m p ↔ rightOK m p c := by simp [rightChoices,caps,port_all]

private theorem left_nd : ∀m,(leftChoices m).Nodup := by decide
private theorem move_nd : ∀m p,(moves m p).Nodup := by
  intro m ⟨a,b⟩;cases m <;> cases a <;> cases b <;> decide
private theorem right_nd : ∀m p,(rightChoices m p).Nodup := by
  intro m ⟨a,b⟩;cases m <;> cases a <;> cases b <;> decide

inductive Tail : Nat→Type
  | endCap (c : Cap) : Tail 0
  | rung {n : Nat} (dir : Bool) (nextPort : Port) (tail : Tail n) : Tail (n+1)

def TailLegal (endMark : Bool) (start : Port) : (ds : List Bool)→Tail ds.length→Prop
  | [], .endCap c => rightOK endMark start c
  | m::ds,.rung d q tail => middleOK m start d q ∧ TailLegal endMark q ds tail

def tails (endMark : Bool) (start : Port) : (ds : List Bool)→List (Tail ds.length)
  | [] => (rightChoices endMark start).map Tail.endCap
  | mark::ds => (moves mark start).flatMap (fun (dir,p)=>(tails endMark p ds).map (Tail.rung dir p))

theorem tail_complete (r : Bool) (p : Port) (ds : List Bool) (x : Tail ds.length) :
    x∈tails r p ds ↔ TailLegal r p ds x := by
  induction ds generalizing p with
  | nil => cases x with | endCap c => simp [tails,TailLegal,right_all]
  | cons m ds ih =>
    cases x with | rung v q tail =>
      constructor
      · intro member
        obtain ⟨⟨d,u⟩,ok,x⟩ := List.mem_flatMap.mp member
        obtain ⟨l,good,eq⟩ := List.mem_map.mp x
        obtain ⟨rfl,rfl,rfl⟩ := Tail.rung.inj eq
        exact ⟨(move_all _ _ _ _).mp ok,(ih _ _).mp good⟩
      · rintro ⟨ok,t⟩
        exact List.mem_flatMap.mpr ⟨(v,q),(move_all _ _ _ _).mpr ok,List.mem_map.mpr ⟨tail,(ih _ _).mpr t,rfl⟩⟩

private theorem disjoint_products (xs : List α) (nd : xs.Nodup) (ys : α→List β) (each : ∀x∈xs,(ys x).Nodup)
    (f : α→β→γ) (inject : ∀{x y a b}, f x a=f y b → x=y ∧ a=b) :
    (xs.flatMap fun x=>(ys x).map (f x)).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨far,tail⟩ := List.nodup_cons.mp nd
    apply List.nodup_append.mpr
    refine ⟨List.pairwise_map.mpr ((each x (by simp)).imp (fun ne eq=>ne (inject eq).2)),
      ih tail (fun z hz=>each _ (List.mem_cons_of_mem _ hz)),?_⟩
    intro p hp q hq eq
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨v,hv,rest⟩ := List.mem_flatMap.mp hq
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp rest
    exact far ((inject eq).1 ▸ hv)

theorem tails_unique (r : Bool) (p : Port) (ds : List Bool) : (tails r p ds).Nodup := by
  induction ds generalizing p with
  | nil => exact List.pairwise_map.mpr ((right_nd r p).imp (fun ne h=>ne (Tail.endCap.inj h)))
  | cons m ds ih =>
    apply disjoint_products (moves m p) (move_nd m p) (fun q=>tails r q.2 ds) (fun q _=>ih q.2)
      (fun q x=>Tail.rung q.1 q.2 x)
    intro ⟨v,p⟩ ⟨u,q⟩ a b eq
    obtain ⟨rfl,rfl,rfl⟩ := Tail.rung.inj eq
    exact ⟨rfl,rfl⟩

abbrev Diagram (w : List Bool) := (Cap×Port)×Tail w.length

def Legal (l r : Bool) (w : List Bool) (v : Diagram w) :=
  leftOK l v.1.1 v.1.2 ∧ TailLegal r v.1.2 w v.2

def orientations (l : Bool) (w : List Bool) (r : Bool) :=
  (leftChoices l).flatMap fun c=>(tails r c.2 w).map (Prod.mk c)

theorem complete (l r : Bool) (w : List Bool) (v : Diagram w) :
    v∈orientations l w r ↔ Legal l r w v := by
  rcases v with ⟨⟨c,p⟩,t⟩
  constructor
  · intro h
    obtain ⟨s,ok,rest⟩ := List.mem_flatMap.mp h
    obtain ⟨a,good,eq⟩ := List.mem_map.mp rest
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨(left_all _ _ _).mp ok,(tail_complete _ _ _ _).mp good⟩
  · rintro ⟨a,b⟩
    exact List.mem_flatMap.mpr ⟨_,(left_all _ _ _).mpr a,List.mem_map.mpr ⟨_,(tail_complete _ _ _ _).mpr b,rfl⟩⟩

theorem unique (l r : Bool) (w : List Bool) : (orientations l w r).Nodup :=
  disjoint_products _ (left_nd l) _ (fun c _=>tails_unique r c.2 w) _ (fun eq=>Prod.mk.inj eq)

private theorem local_left : leftChoices true=[((false,true),mode true),((true,false),mode true),((true,true),mode false)] ∧
    leftChoices false=[((false,false),mode true),((false,true),mode false),((true,false),mode false)] := by decide

private theorem middle_values (m : Bool) (p : Bool) (f : Port→Nat) :
    ((moves m (mode p)).map (fun q=>f q.2)).sum =
      match m,p with
      | true,false => f (mode false)+f (mode true)
      | true,true => f (mode true)
      | false,false => f (mode false)
      | false,true => f (mode false)+f (mode true) := by
  cases m <;> cases p <;> simp [moves,mode,middleOK,ports,bit,topQuota,bottomQuota] <;> omega

private theorem right_values (r p : Bool) :
    (rightChoices r (mode p)).length=if r=p then 1 else 2 := by cases r <;> cases p <;> decide

private theorem sum_region (ds : List Bool) (left right : Nat) (r : Bool) :
    left*(tails r (mode false) ds).length+right*(tails r (mode true) ds).length =
      finish (ds.foldl Ladder.rung (left,right)) r := by
  induction ds generalizing left right with
  | nil => cases r <;> simp [tails,right_values,finish] <;> omega
  | cons m ds ih =>
    have s (p : Bool) : (tails r (mode p) (m::ds)).length =
        ((moves m (mode p)).map (fun q=>(tails r q.2 ds).length)).sum := by
      simp [tails,List.length_flatMap]
    rw [s,s,middle_values m false (fun q=>(tails r q ds).length),
      middle_values m true (fun q=>(tails r q ds).length)]
    cases m
    · simpa [Ladder.rung,Nat.add_mul,Nat.mul_add,Nat.add_assoc] using ih (left+right) right
    · simpa [Ladder.rung,Nat.add_mul,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih left (left+right)

/-- The ordinary transfer counts the actual fitting orientations on all
the cap, rail, and rung edges of the contracted graph. -/
theorem transfer_count (l r : Bool) (ds : List Bool) : (orientations l ds r).length=value l ds r := by
  have lim := sum_region ds (initial l).1 (initial l).2 r
  rw [orientations,List.length_flatMap]
  cases l <;> simp [local_left.1,local_left.2,initial,value,Nat.two_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] at lim ⊢ <;> omega

end MuThree.Ladder.Graph
