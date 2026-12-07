import MuThree.OrdinaryAxialCount

namespace MuThree.Ladder.Axial
open Graph

/-- Signed incident edges. A true sign means the reference direction
points out of the vertex. -/
def incident (n : Int) : Place→List Step
  | .top c => [(.rung c,true)] ++ (if 0<c then [(.topOut (c-1),false)] else []) ++ (if c<n then [(.topIn c,true)] else [])
  | .bottom c => [(.rung c,false)] ++ (if 0<c then [(.bottomOut (c-1),false)] else []) ++ (if c<n then [(.bottomIn c,true)] else [])
  | .upper i => [(.topIn i,false),(.topOut i,true)]
  | .lower i => [(.bottomIn i,false),(.bottomOut i,true)]

theorem incidence_all {n : Nat} (p : Place) (v : Valid n p) (s : Step) :
    s∈incident n p ↔ edgeValid n s.1 ∧ (directed s).1=p := by
  rcases s with ⟨e,d⟩
  cases p <;> cases e <;> cases d <;> simp [Valid] at v <;>
    simp [incident,directed,ends,edgeValid] <;> (repeat' split) <;> (try simp_all) <;> omega

theorem incidence_unique (n : Int) (p : Place) : (incident n p).Nodup := by
  cases p <;> simp [incident] <;> (repeat' split) <;> simp

def outDegree (n : Int) (f : Edge→Bool) (p : Place) := ((incident n p).map (fun s=>bit (adjusted f s))).sum

def Units (n : Int) (f : Edge→Bool) :=
  (outDegree n f (.top 0)=1 ∧ outDegree n f (.bottom 0)=1) ∧
  (outDegree n f (.top n)=1 ∧ outDegree n f (.bottom n)=1) ∧
  ∀i : Int, 0≤i → i<n → outDegree n f (.upper i)=1 ∧ outDegree n f (.lower i)=1

theorem join_degree (n : Int) (f : Edge→Bool) (c : Int) (lo : 0<c) (hi : c<n) :
    outDegree n f (.top c)=atTop f c ∧ outDegree n f (.bottom c)=atBottom f c := by
  simp [outDegree,incident,lo,hi,adjusted,atTop,atBottom,Nat.add_assoc]

private theorem left_unit (n : Int) (h : 3≤n) (f : Edge→Bool) :
    Bivalent f (pieces n .leftOuter) ↔
      (outDegree n f (.top 0)=1 ∧ outDegree n f (.bottom 0)=1) ∧
        (outDegree n f (.upper 0)=1 ∧ outDegree n f (.lower 0)=1) := by
  simp [pieces,Bivalent,adjusted,outDegree,incident,show (0:Int)<n by omega]
  cases f (.topIn 0) <;> cases f (.topOut 0) <;> cases f (.bottomIn 0) <;>
    cases f (.bottomOut 0) <;> cases f (.rung 0) <;> decide

private theorem right_unit (n : Int) (h : 3≤n) (f : Edge→Bool) :
    Bivalent f (pieces n .rightOuter) ↔
      (outDegree n f (.top n)=1 ∧ outDegree n f (.bottom n)=1) ∧
        (outDegree n f (.upper (n-1))=1 ∧ outDegree n f (.lower (n-1))=1) := by
  simp [pieces,Bivalent,adjusted,outDegree,incident,show (0:Int)<n by omega]
  cases f (.topIn (n-1)) <;> cases f (.topOut (n-1)) <;> cases f (.bottomIn (n-1)) <;>
    cases f (.bottomOut (n-1)) <;> cases f (.rung n) <;> decide

private theorem middle_unit (n i : Int) (f : Edge→Bool) :
    (Bivalent f (pieces n (.top i)) ↔ outDegree n f (.upper i)=1) ∧
    (Bivalent f (pieces n (.bottom i)) ↔ outDegree n f (.lower i)=1) := by
  simp [Bivalent,pieces,outDegree,incident,adjusted]

theorem units_iff {n : Int} (big : 3≤n) (f : Edge→Bool) :
    (∀l, laneValid n l → Bivalent f (pieces n l)) ↔ Units n f := by
  constructor
  · intro ok
    obtain ⟨left,zero⟩ := (left_unit n big f).mp (ok .leftOuter trivial)
    obtain ⟨right,last⟩ := (right_unit n big f).mp (ok .rightOuter trivial)
    refine ⟨left,right,?_⟩
    intro i lo hi
    by_cases z : i=0
    · exact z ▸ zero
    by_cases endp : i=n-1
    · exact endp ▸ last
    exact ⟨(middle_unit n i f).1.mp (ok (.top i) ⟨by omega,by omega⟩),
      (middle_unit n i f).2.mp (ok (.bottom i) ⟨by omega,by omega⟩)⟩
  · rintro ⟨left,right,along⟩ l valid
    cases l with
    | leftDirect | rightDirect | across => trivial
    | leftOuter => exact (left_unit n big f).mpr ⟨left,along 0 (by omega) (by omega)⟩
    | rightOuter => exact (right_unit n big f).mpr ⟨right,along (n-1) (by omega) (by omega)⟩
    | top c => exact (middle_unit n c f).1.mpr (along c (by have := valid.1;omega) (by have := valid.2;omega)).1
    | bottom c => exact (middle_unit n c f).2.mpr (along c (by have := valid.1;omega) (by have := valid.2;omega)).2

theorem degree_count (l : Bool) (ds : List Bool) (r : Bool) :
    (∀f, f∈roster l ds r ↔ Units (ds.length+3 : Nat) (extend f) ∧ trivalent (extend f) l ds r) ∧
      (roster l ds r).Nodup ∧ (roster l ds r).length=value l ds r := by
  obtain ⟨all,other⟩ := fitting_count l ds r
  exact ⟨fun f=>(all f).trans (and_congr_left fun _=>units_iff (by omega) _),other⟩

end MuThree.Ladder.Axial
