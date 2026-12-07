import MuThree.HoneycombGeometry

/-! §5, pp. 28–29. The vertices of the primal web are the triangular faces
of the infinite dual lattice incident to at least one chosen hexagon. A
triangle with just one chosen center gives a bivalent vertex and therefore
a leg. The two orientations are the bipartition. -/
namespace MuThree.Honeycomb.Disk
open MuThree.Honeycomb

structure Vertex where
  down : Bool
  u : Int
  v : Int
  deriving DecidableEq, Repr

def centers (x : Vertex) (i : Fin 3) : Axial :=
  let base : Axial := if x.down then (-x.u-1,-x.v-1) else (x.u,x.v)
  let c : Axial := if i=0 then base else if i=1 then (base.1+1,base.2) else (base.1,base.2+1)
  if x.down then (-c.1,-c.2) else c

def incident (L : Nat) (x : Vertex) (i : Fin 3) := inDisk L (centers x i)
def IsLeg (L : Nat) (x : Vertex) := ∃ i : Fin 3, incident L x i ∧ ∀ j, incident L x j → j=i

def mirror (x : Vertex) : Vertex := ⟨!x.down,-x.u-1,-x.v-1⟩

theorem reflected (L : Nat) (x : Vertex) (i : Fin 3) :
    incident L (mirror x) i ↔ incident L x i := by
  rcases x with ⟨d,u,v⟩
  have cases3 : i=0 ∨ i=1 ∨ i=2 := by revert i; decide
  cases d <;> rcases cases3 with rfl|rfl|rfl <;> simp [incident,centers,mirror,inDisk] <;> omega

theorem mirror_twice (x : Vertex) : mirror (mirror x) = x := by
  rcases x with ⟨d,u,v⟩
  simp [mirror]
  omega

abbrev FaceIndex := Fin 3
def upperLeg (L : Nat) (side : FaceIndex) (t : Fin (L+1)) : Vertex :=
  if side=0 then ⟨false,t.val,(L:Int)-t.val⟩
  else if side=1 then ⟨false,-(L:Int)-1,t.val⟩
  else ⟨false,t.val,-(L:Int)-1⟩

def leg (L : Nat) (down : Bool) (side : FaceIndex) (t : Fin (L+1)) : Vertex :=
  if down then mirror (upperLeg L side t) else upperLeg L side t

private theorem three (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by revert i; decide

theorem upper_iff (L : Nat) (u v : Int) (i : FaceIndex) :
    (incident L ⟨false,u,v⟩ i ∧ ∀ j, incident L ⟨false,u,v⟩ j → j=i) ↔
    (if i=0 then 0≤u ∧ u≤L ∧ v=L-u
      else if i=1 then u= -(L:Int)-1 ∧ 0≤v ∧ v≤L else v= -(L:Int)-1 ∧ 0≤u ∧ u≤L) := by
  have all (P : FaceIndex → Prop) : (∀ j, P j) ↔ P 0 ∧ P 1 ∧ P 2 :=
    ⟨fun h => ⟨h _,h _,h _⟩,fun h j => by rcases three j with rfl|rfl|rfl <;> simp_all⟩
  rw [all]
  rcases three i with rfl|rfl|rfl <;> simp [incident,centers,inDisk] <;> omega

theorem upper_param (L : Nat) (i : FaceIndex) (t : Fin (L+1)) :
    incident L (upperLeg L i t) i ∧ ∀ j, incident L (upperLeg L i t) j → j=i := by
  have ht := t.isLt
  rcases three i with rfl|rfl|rfl <;>
    simp only [upperLeg,show (1:Fin 3)≠0 by decide,show (2:Fin 3)≠0 by decide,
      show (2:Fin 3)≠1 by decide,if_false] <;> apply (upper_iff ..).mpr <;> simp <;> omega

theorem port (L : Nat) (d : Bool) (i : FaceIndex) (t : Fin (L+1)) : IsLeg L (leg L d i t) := by
  refine ⟨i,?_⟩
  cases d <;> simp only [leg,Bool.false_eq_true,if_false,if_true,reflected] <;> exact upper_param L i t

private theorem pick_upper (L : Nat) (u v : Int) (i : FaceIndex)
    (h : incident L ⟨false,u,v⟩ i ∧ ∀ j, incident L ⟨false,u,v⟩ j → j=i) :
    ∃ t : Fin (L+1), upperLeg L i t = ⟨false,u,v⟩ := by
  have a := (upper_iff L u v i).mp h
  rcases three i with rfl|rfl|rfl
  · simp at a
    exact ⟨⟨u.toNat,by omega⟩,by simp [upperLeg]; omega⟩
  · simp at a
    exact ⟨⟨v.toNat,by omega⟩,by simp [upperLeg]; omega⟩
  · simp at a
    exact ⟨⟨u.toNat,by omega⟩,by simp [upperLeg]; omega⟩

theorem complete (L : Nat) (x : Vertex) (h : IsLeg L x) :
    ∃ i t, leg L x.down i t=x := by
  rcases x with ⟨d,u,v⟩
  obtain ⟨i,hi⟩ := h
  cases d with
  | false => obtain ⟨t,ht⟩ := pick_upper _ _ _ i hi; exact ⟨i,t,ht⟩
  | true =>
    have ht : incident L (mirror ⟨true,u,v⟩) i ∧
        ∀ j, incident L (mirror ⟨true,u,v⟩) j → j=i := by simpa only [reflected] using hi
    obtain ⟨t,e⟩ := pick_upper _ _ _ i ht
    refine ⟨i,t,?_⟩
    change mirror (upperLeg L i t) = _
    rw [e]
    exact mirror_twice ⟨true,u,v⟩

theorem port_distinct (L : Nat) {d e : Bool} {i j : FaceIndex} {t s : Fin (L+1)}
    (h : leg L d i t = leg L e j s) : d=e ∧ i=j ∧ t=s := by
  have hd := congrArg Vertex.down h
  have getD (a : Bool) (b : FaceIndex) (c : Fin (L+1)) : (leg L a b c).down=a := by
    cases a <;> rcases three b with rfl|rfl|rfl <;> rfl
  rw [getD,getD] at hd
  subst e
  have upper : upperLeg L i t=upperLeg L j s := by
    cases d with
    | false => exact h
    | true => simpa only [leg,if_true,mirror_twice] using congrArg mirror h
  have u := (upper_param L i t).2 j (upper ▸ (upper_param L j s).1)
  subst j
  refine ⟨rfl,rfl,?_⟩
  apply Fin.ext
  rcases three i with rfl|rfl|rfl <;> simp [upperLeg] at upper <;> omega

/-- Every vertex of H_L admits a coordinate in a box of side 2L+2, with
two triangle orientations. Hence there are at most 2(2L+2)^2 vertices. -/
theorem vertex_box (L : Nat) (x : Vertex) (i : FaceIndex) (h : incident L x i) :
    -(L:Int)-1≤x.u ∧ x.u≤L ∧ -(L:Int)-1≤x.v ∧ x.v≤L := by
  rcases x with ⟨d,u,v⟩
  cases d <;> rcases three i with rfl|rfl|rfl <;> simp [incident,centers,inDisk] at h ⊢ <;> omega

end MuThree.Honeycomb.Disk
