import MuThree.StripChainGeometry
import MuThree.OrdinaryLadderGraph

/-! The red faces and their induced adjacency in the axial flower chain
(§3A, lines 938–943). The four kinds of vertices below name every
selected honeycomb face once. -/
namespace MuThree.Ladder.Axial
open StripChainGeometry

inductive Place
  | top (c : Int) | bottom (c : Int) | upper (i : Int) | lower (i : Int)
  deriving DecidableEq

def coords : Place→Point
  | .top c => (c-1,c)
  | .bottom c => (c,c-1)
  | .upper i => (i-1,i+1)
  | .lower i => (i+1,i-1)

def Valid (n : Nat) : Place→Prop
  | .top c | .bottom c => 0≤c ∧ c≤(n:Int)
  | .upper i | .lower i => 0≤i ∧ i<(n:Int)

def Selected (n : Nat) (p : Point) :=
  ∃i : Int, 0≤i ∧ i<(n:Int) ∧ (p.1-i,p.2-i)∈directions

def Neighbor (p q : Point) := (q.1-p.1,q.2-p.2)∈directions

theorem coords_injective {p q : Place} (eq : coords p=coords q) : p=q := by
  cases p <;> cases q <;> simp_all [coords,Prod.mk.injEq] <;> omega

theorem selected_vertices (n : Nat) (positive : 0<n) (p : Point) :
    Selected n p ↔ ∃v : Place, Valid n v ∧ coords v=p := by
  rcases p with ⟨x,y⟩
  constructor
  · rintro ⟨i,lo,hi,h⟩
    simp [directions,Prod.mk.injEq] at h
    rcases h with h|h|h|h|h|h
    · exact ⟨.bottom (i+1),by simp [Valid];omega,by simp [coords];omega⟩
    · exact ⟨.top (i+1),by simp [Valid];omega,by simp [coords];omega⟩
    · exact ⟨.upper i,⟨lo,hi⟩,by simp [coords];omega⟩
    · exact ⟨.top i,by simp [Valid];omega,by simp [coords];omega⟩
    · exact ⟨.bottom i,by simp [Valid];omega,by simp [coords];omega⟩
    · exact ⟨.lower i,⟨lo,hi⟩,by simp [coords];omega⟩
  · rintro ⟨v,h,eq⟩
    cases v with
    | top c =>
      by_cases edge : c=(n:Int)
      · exact ⟨c-1,by omega,by omega,by simp [coords] at eq;simp [directions,Prod.mk.injEq];omega⟩
      · exact ⟨c,by exact h.1,by have := h.2;omega,by simp [coords] at eq;simp [directions,Prod.mk.injEq];omega⟩
    | bottom c =>
      by_cases edge : c=(n:Int)
      · exact ⟨c-1,by omega,by omega,by simp [coords] at eq;simp [directions,Prod.mk.injEq];omega⟩
      · exact ⟨c,by exact h.1,by have := h.2;omega,by simp [coords] at eq;simp [directions,Prod.mk.injEq];omega⟩
    | upper i => exact ⟨i,h.1,h.2,by simp [coords] at eq;simp [directions,Prod.mk.injEq];omega⟩
    | lower i => exact ⟨i,h.1,h.2,by simp [coords] at eq;simp [directions,Prod.mk.injEq];omega⟩

/-- The five kinds of elementary adjacency have fixed reference directions. -/
inductive Edge
  | rung (c : Int) | topIn (i : Int) | topOut (i : Int) | bottomIn (i : Int) | bottomOut (i : Int)
  deriving DecidableEq

def ends : Edge→Place×Place
  | .rung c => (.top c,.bottom c)
  | .topIn i => (.top i,.upper i)
  | .topOut i => (.upper i,.top (i+1))
  | .bottomIn i => (.bottom i,.lower i)
  | .bottomOut i => (.lower i,.bottom (i+1))

def edgeValid (n : Nat) : Edge→Prop
  | .rung c => 0≤c ∧ c≤(n:Int)
  | .topIn i | .topOut i | .bottomIn i | .bottomOut i => 0≤i ∧ i<(n:Int)

def Joins : Place→Place→Prop
  | .top c,.bottom d | .bottom c,.top d => c=d
  | .top c,.upper i | .bottom c,.lower i => c=i ∨ c=i+1
  | .upper i,.top c | .lower i,.bottom c => c=i ∨ c=i+1
  | _,_ => False

theorem actual_adjacency (p q : Place) : Neighbor (coords p) (coords q) ↔ Joins p q := by
  cases p <;> cases q <;> simp [Neighbor,coords,directions,Joins,Prod.mk.injEq] <;> omega

theorem oriented_edge_set (n : Nat) (p q : Place) (vp : Valid n p) (vq : Valid n q) :
    Joins p q ↔ ∃e, edgeValid n e ∧ (ends e=(p,q) ∨ ends e=(q,p)) := by
  constructor
  · intro h
    cases p <;> cases q <;> simp [Joins] at h
    all_goals first | subst_vars;exact ⟨.rung _,vp,by first | exact Or.inl rfl | exact Or.inr rfl⟩ | skip
    all_goals rcases h with h|h <;> subst_vars
    all_goals first
      | exact ⟨.topIn _,vp,by first | exact Or.inl rfl | exact Or.inr rfl⟩
      | exact ⟨.topIn _,vq,by first | exact Or.inl rfl | exact Or.inr rfl⟩
      | exact ⟨.topOut _,vp,by first | exact Or.inl rfl | exact Or.inr rfl⟩
      | exact ⟨.topOut _,vq,by first | exact Or.inl rfl | exact Or.inr rfl⟩
      | exact ⟨.bottomIn _,vp,by first | exact Or.inl rfl | exact Or.inr rfl⟩
      | exact ⟨.bottomIn _,vq,by first | exact Or.inl rfl | exact Or.inr rfl⟩
      | exact ⟨.bottomOut _,vp,by first | exact Or.inl rfl | exact Or.inr rfl⟩
      | exact ⟨.bottomOut _,vq,by first | exact Or.inl rfl | exact Or.inr rfl⟩
  · rintro ⟨e,_,h|h⟩ <;> cases e <;> simp [ends] at h <;> obtain ⟨rfl,rfl⟩ := h <;> simp [Joins]

theorem unique_edge {a b : Edge} (h : ends a=ends b ∨ ends a=(ends b).swap) : a=b := by
  cases a <;> cases b <;> simp_all [ends] <;> omega

end MuThree.Ladder.Axial
