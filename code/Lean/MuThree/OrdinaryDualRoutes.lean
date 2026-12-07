import MuThree.OrdinaryConsecutive
import MuThree.OrdinaryPigmentSites

/-! Dual paths for the remark at the end of §4E. At every physical free
ray the immediately following material ray bounds one outside sector.
It is an exposed side of one uniquely determined selected tile, even at a
new marked subdivision vertex. A neighboring core hexagon is available
on the other side. Between successive core hexagons the top common petal
gives two explicit dual steps. -/
namespace MuThree.OrdinaryDualRoutes
open OrdinaryMixed OrdinaryConsecutive
open StripAxial (P Chart centerPresent chartAt tiles marks splits edge tilePoints)
open StripChainGeometry (translate directions)
open Double.Diagram (rot)

def nearby (p q:P) := (q.1-p.1,q.2-p.2)∈directions

def core (k:Int) : P := (k,k)
def bridge (k:Int) : P := (k,k+1)

def corner (p:P) (i:Fin 6) := StripAxial.plus (StripAxial.xy p) StripAxial.corners[i.val]!
def next (i:Fin 6) : Fin 6 := ⟨(i.val+1)%6,by omega⟩
def shared (p q:P) := ∃i j:Fin 6,corner p i=corner q (next j) ∧ corner p (next i)=corner q j

instance (p q:P) : Decidable (shared p q) := by unfold shared;infer_instance

private theorem corner_add (p q:P) (i:Fin 6) : corner (StripAxial.plus p q) i=StripAxial.plus (StripAxial.xy p) (corner q i) := by
  rcases p with ⟨a,b⟩;rcases q with ⟨c,d⟩
  simp only [corner,StripAxial.xy,StripChainGeometry.center,StripAxial.plus,Prod.mk.injEq];omega

private theorem side_list : directions.all (fun q=>decide (shared (0,0) q))=true := by
  unfold shared;native_decide

theorem material_side (p q:P) (adj:nearby p q) : shared p q := by
  let d:P:=(q.1-p.1,q.2-p.2)
  have near:d∈directions:=adj
  have side:shared (0,0) d:=of_decide_eq_true (List.all_eq_true.mp side_list d near)
  obtain ⟨i,j,a,b⟩:=side
  have pO:StripAxial.plus p (0,0)=p:=by cases p;simp [StripAxial.plus]
  have pD:StripAxial.plus p d=q:=by cases p;cases q;simp [StripAxial.plus,d] <;> omega
  refine ⟨i,j,?_,?_⟩
  · rw [←pO,←pD,corner_add,corner_add,a]
  · rw [←pO,←pD,corner_add,corner_add,b]

private theorem opposite {p q:P} (adj:nearby p q) : nearby q p := by
  rcases p with ⟨a,b⟩;rcases q with ⟨c,d⟩;simp [nearby,directions,Prod.mk.injEq] at *;omega

def faceOf (c:Chart) (j:Nat) : Option (P×Int) := do
  let f:=frame c;let a:=f.name (rot f.bound j)
  let ss←splits (tiles c) (marks c)
  let [p]:=(tiles c).filter (fun t=>(OrdinaryPigmentSites.rim ss t).contains (edge a.origin a.target)) | none
  let k←[-1,0,1].find? (fun k=>centerPresent c k && (directions.contains (p.1-k,p.2-k)))
  return (p,k)

def faceTest (c:Chart) (j:Nat) : Bool :=
  let f:=frame c
  match faceOf c j with
  | none=>false
  | some (p,k)=>
    ((f.name (rot f.bound j)).free==false) && centerPresent c k &&
    directions.contains (p.1-k,p.2-k) && (p.1 != p.2) &&
    ((f.name j).origin==(f.name (rot f.bound j)).origin)

def physical (c:Chart) := let f:=frame c;∀j:Fin f.graph.size,f.bound≤j.val → (f.name j).free=true → faceTest c j=true
instance (c:Chart) : Decidable (physical c) := by unfold physical;infer_instance
set_option maxRecDepth 100000 in
private theorem chart_checks : StripSix.options.all (fun w=>StripSix.options.all (fun e=>decide (physical ⟨w,e⟩)))=true := by native_decide

private theorem chart_physical (c:Chart) : physical c :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp chart_checks c.west (StripSix.all_options _)) c.east (StripSix.all_options _))

theorem core_in_window (ms:List Bool) (i:Nat) (hi:i≤ms.length) (k:Int) (inwin:centerPresent (chartAt ms i) k=true) :
    0≤(i:Int)+k ∧ (i:Int)+k≤ms.length := by
  obtain ⟨w,e⟩:=StripAxial.slot_status ms i hi
  simp [centerPresent,w,e] at inwin
  omega

abbrev Sector (ms:List Bool) := {d:Dart ms // Free d=true}

/-- A genuine one-edge crossing from the post-leg sector to a bounded
tile. Its unique owner is read from actual expanded sides of all cells. -/
def peripheral {ms:List Bool} (d:Sector ms) (p:P) :=
  ∃a k,faceOf (chartAt ms d.val.place) d.val.index=some (a,k) ∧ p=translate d.val.place a

def occupied (ms:List Bool) (p:P) := StripChainGeometry.inChain (ms.length+1) p

theorem at_boundary {ms:List Bool} (d:Sector ms) :
    ∃p k, peripheral d p ∧ k≤ms.length ∧ occupied ms p ∧ nearby p (core k) ∧ shared p (core k) := by
  let i:=d.val.place;let c:=chartAt ms i;let j:=d.val.index
  have f:=chart_physical c ⟨j,d.val.valid⟩ d.val.body d.property
  cases look:faceOf c j with
  | none=>simp [faceTest,look] at f
  | some pair=>
    obtain ⟨a,t⟩:=pair
    simp only [faceTest,look,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at f
    have target : centerPresent c t=true:=f.1.1.1.2
    have near : (a.1-t,a.2-t)∈directions:=f.1.1.2
    have hi:=core_in_window ms i d.val.present t target
    let k:=((i:Int)+t).toNat
    have cast :(k:Int)=i+t:=Int.toNat_of_nonneg hi.1
    let p:=translate i a
    have fromCore:nearby (core k) p:=by
      change ((a.1+i)-(k:Int),(a.2+i)-(k:Int))∈directions
      rw [cast,show a.1+i-(i+t)=a.1-t by omega,show a.2+i-(i+t)=a.2-t by omega];exact near
    have valid:occupied ms p:=⟨k,by omega,List.mem_cons_of_mem _ fromCore⟩
    exact ⟨p,k,⟨a,t,look,rfl⟩,by omega,valid,opposite fromCore,material_side _ _ (opposite fromCore)⟩

theorem occupied_core (ms:List Bool) (i:Nat) (h:i≤ms.length) : occupied ms (core i) := by
  exact ⟨i,by omega,by simp [StripChainGeometry.tileInFlower,StripChainGeometry.offsets,core]⟩

theorem center_bridge (ms:List Bool) (i:Nat) (h:i<ms.length) : occupied ms (bridge i) ∧
    shared (core i) (bridge i) ∧ shared (bridge i) (core (i+1:Nat)) := by
  have e:nearby (core i) (bridge i):=by simp [nearby,core,bridge,directions] <;> omega
  have f:nearby (bridge i) (core (i+1:Nat)):=by simp [nearby,core,bridge,directions] <;> omega
  exact ⟨⟨i,by omega,List.mem_cons_of_mem _ e⟩,material_side _ _ e,material_side _ _ f⟩

inductive Region (ms:List Bool) where
  | tile (p:P)
  | sector (s:Sector ms)

inductive Cross (ms:List Bool) : Region ms→Region ms→Prop where
  | tile {p q} : occupied ms p → occupied ms q → shared p q → Cross ms (.tile p) (.tile q)
  | exposed {s p} : peripheral s p → Cross ms (.sector s) (.tile p)
  | back {a b} : Cross ms a b → Cross ms b a

inductive Route (ms:List Bool) : Region ms→Region ms→Nat→Prop where
  | stay (p) : Route ms p p 0
  | step {p q} : Cross ms p q → Route ms p q 1
  | append {p q r i j} : Route ms p q i → Route ms q r j → Route ms p r (i+j)

theorem reverse {ms p q k} (r:Route ms p q k) : Route ms q p k := by
  induction r with
  | stay=>exact .stay _
  | step e=>exact .step (.back e)
  | append _ _ a b=>exact Nat.add_comm _ _ ▸ Route.append b a

private theorem onward (ms:List Bool) (i len:Nat) (h:i+len≤ms.length) :
    Route ms (.tile (core i)) (.tile (core (i+len:Nat))) (2*len) := by
  induction len with
  | zero=>exact .stay _
  | succ len ih=>
    have bound:i+len<ms.length:=by omega
    obtain ⟨valid,west,east⟩:=center_bridge ms (i+len) bound
    let a:=Route.step (Cross.tile (occupied_core _ _ (by omega : i+len≤ms.length)) valid west)
    let b:=Route.step (Cross.tile valid (occupied_core _ _ (by omega : i+len+1≤ms.length)) east)
    have glue:Route ms (.tile (core i)) (.tile (core (i+len+1:Nat))) (2*len+2):=(ih (by omega)).append (a.append b)
    simpa [Nat.mul_add,Nat.add_assoc] using glue

theorem between_centers (ms:List Bool) (i j:Nat) (hi:i≤ms.length) (hj:j≤ms.length) :
    ∃k≤2*ms.length,Route ms (.tile (core i)) (.tile (core j)) k := by
  by_cases le:i≤j
  · have eq:i+(j-i)=j:=by omega
    exact ⟨_,by omega,eq ▸ onward ms i (j-i) (by omega)⟩
  · have eq:j+(i-j)=i:=by omega
    exact ⟨_,by omega,reverse (eq ▸ onward ms j (i-j) (by omega))⟩

/-- The physical crossing route, for arbitrary start and end sectors and
arbitrary marking: two exposed-to-core paths and the chain of actual
shared core/petal edges. No graph-diameter or tableau estimate is assumed. -/
theorem sectors (ms:List Bool) (s t:Sector ms) :
    ∃k≤2*(ms.length+2),Route ms (.sector s) (.sector t) k := by
  obtain ⟨a,i,sa,hi,oa,_,aj⟩:=at_boundary s
  obtain ⟨b,j,tb,hj,ob,_,bj⟩:=at_boundary t
  obtain ⟨k,bd,trip⟩:=between_centers ms i j hi hj
  have left:Route ms (.sector s) (.tile (core i)) 2:=(Route.step (.exposed sa)).append (.step (.tile oa (occupied_core _ _ hi) aj))
  have right:Route ms (.sector t) (.tile (core j)) 2:=(Route.step (.exposed tb)).append (.step (.tile ob (occupied_core _ _ hj) bj))
  exact ⟨2+k+2,by omega,(left.append trip).append (reverse right)⟩

end MuThree.OrdinaryDualRoutes
