import Applications.DiskFlowerPacking
/-! The §4I packing on the full web diskoid, including pieces joined at
boundary vertices and bare arcs. A primal trivalent vertex is a triangle
of a unique piece. The packed flowers use only interior dual vertices. -/
namespace MuThree.Application.WebDiskoid
open Finset
open scoped BigOperators

def Component.bounded : Component → ℕ
  | .arc => 0
  | .trivalent T _ => T.rimᶜ.card

def Web.bounded (W : Web) := ∑i,(W.piece i).bounded

structure Flowers (T : Disk) where
  centers : Finset T.V
  good : centers⊆T.good
  separate : T.Separated centers
  petals (v) (hv : v∈centers) : ∃p : Fin 6→T.V, Function.Injective p ∧ (∀u,u∈T.nbr v ↔ ∃i,p i=u) ∧
    ∀i,p i∉T.rim ∧ T.valence (p i)=6 ∧ p (i+1)∈T.nbr (p i)

def Flowers.uses {T : Disk} (P : Flowers T) (v : T.V) (site : Fin T.triangles) : Prop :=
  ∃j : Fin 3,T.origin (.inr (site,j))∈T.closed v

private theorem in_triangle (T : Disk) (s : Fin T.triangles) (i j : Fin 3) :
    T.origin (.inr (s,j))∈T.closed (T.origin (.inr (s,i))) := by
  have around (k : Fin 3) : T.origin (.inr (s,k+1))∈T.nbr (T.origin (.inr (s,k))) :=
    T.nbr_mem.mpr ⟨.inr (s,k),rfl,rfl⟩
  by_cases same : j=i
  · subst j;exact Finset.mem_insert_self _ _
  apply Finset.mem_insert_of_mem
  have cyclic : ∀a b : Fin 3,b≠a → b=a+1 ∨ a=b+1 := by decide
  have adj := cyclic i j same
  rcases adj with h|h
  · rw [h];exact around i
  · rw [h];exact T.nbr_symm (around j)

theorem Flowers.disjoint {T : Disk} (P : Flowers T) {u v : T.V} (a : u∈P.centers) (b : v∈P.centers) (ne : u≠v)
    {s : Fin T.triangles} (hu : P.uses u s) (hv : P.uses v s) : False := by
  obtain ⟨i,hi⟩:=hu
  obtain ⟨j,hj⟩:=hv
  exact P.separate _ a _ b ne ⟨_,hi,_,hj,in_triangle T s i j⟩

def Planting : Component → Type
  | .arc=>Unit
  | .trivalent T _=>Flowers T

def Planting.count : (c : Component)→Planting c→ℕ
  | .arc,_=>0
  | .trivalent _ _,P=>P.centers.card

theorem plant (c : Component) : ∃P : Planting c,
    c.bounded≤33*c.ports+343*Planting.count c P ∧ Planting.count c P≤c.bounded := by
  cases c with
  | arc=>exact ⟨(),by decide,by decide⟩
  | trivalent T flat=>
    obtain ⟨S,inside,sep,grow,budget⟩:=T.packed_flowers flat
    refine ⟨⟨S,inside,sep,grow⟩,budget,Finset.card_le_card ?_⟩
    intro v hv
    exact Finset.mem_compl.mpr (T.good_regular (inside hv) (Finset.mem_insert_self _ _)).1

/-- A family in the whole web. A flower centre in piece i uses sites
with first coordinate i in Web.Site. Disjointness within each such
coordinate is Flowers.disjoint. -/
theorem whole (W : Web) : ∃P : ∀i,Planting (W.piece i),
    let k:=∑i,Planting.count (W.piece i) (P i)
    W.bounded≤33*W.legs+343*k ∧ k≤W.bounded ∧
    ∀A : ℕ,W.legs^2≤A*W.bounded → 66*A≤W.legs → W.legs^2≤686*A*k := by
  choose P h using (fun i : Fin W.count=>plant (W.piece i))
  refine ⟨P,?_⟩
  dsimp only
  let k:=∑i,Planting.count (W.piece i) (P i)
  have b : (∑i,(W.piece i).ports)=W.legs := by simp [Web.legs,Web.Port]
  have total : W.bounded≤33*W.legs+343*k := by
    have s:=Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin W.count))) (fun i _=>(h i).1)
    simpa only [Web.bounded,Finset.sum_add_distrib,←Finset.mul_sum,b,k] using s
  refine ⟨total,Finset.sum_le_sum (fun i _=>(h i).2),?_⟩
  intro A many large
  have t:=Nat.mul_le_mul_left A total
  have u:=Nat.mul_le_mul_right W.legs large
  change W.legs^2≤686*A*k
  nlinarith

end MuThree.Application.WebDiskoid
