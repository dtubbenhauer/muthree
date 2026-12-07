import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-! §5B. Ribbon coordinates of a simple triangulated disk with one marked
exterior face. Oriented sides of that face and of all triangles are the
darts. Pairing opposite darts gives the edges; vertex links are their
rotation orbits. Euler characteristic two refers to the capped surface. -/
namespace MuThree.Application.WebDiskoid
open scoped BigOperators

abbrev Side (b t : ℕ) := Fin b ⊕ (Fin t × Fin 3)

def next {b t} : Side b t → Side b t
  | .inl i => .inl ⟨(i.val+1)%b,Nat.mod_lt _ (by have := i.isLt; omega)⟩
  | .inr (j,k) => .inr (j,k+1)

def opposite {e : ℕ} (d : Fin e × Bool) := (d.1,!d.2)

structure Disk where
  boundary : ℕ
  triangles : ℕ
  edges : ℕ
  vertices : ℕ
  polygon : 3≤boundary
  sides : Side boundary triangles ≃ Fin edges × Bool
  origin : Side boundary triangles → Fin vertices
  usesVertices : Function.Surjective origin
  meet (s) : origin (sides.symm (opposite (sides s)))=origin (next s)
  oneLink (x y) : origin x=origin y ↔ ∃ k : ℕ,
    ((fun z => next (sides.symm (opposite (sides z))))^[k]) x=y
  connected (x y) : Relation.ReflTransGen
    (fun a b => b=next a ∨ b=sides.symm (opposite (sides a))) x y
  simpleBoundary : Function.Injective (fun i => origin (.inl i))
  noLoops (x) : origin x ≠ origin (next x)
  noParallel (x y) : origin x=origin y → origin (next x)=origin (next y) → x=y
  euler : vertices+triangles=edges+1

def Disk.valence (T : Disk) (v : Fin T.vertices) : ℕ :=
  (Finset.univ.filter (fun d => T.origin d=v)).card

def Disk.Nonpositive (T : Disk) : Prop :=
  ∀v, (∀ i : Fin T.boundary, T.origin (.inl i)≠v) → 6≤T.valence v

/-- Angel–Benjamini–Horesh, Theorem 2, for simple triangulated disks. -/
def ABH : Prop := ∀ T : Disk, T.Nonpositive → 12*T.vertices≤(T.boundary+3)^2

theorem side_count (T : Disk) : T.boundary+3*T.triangles=2*T.edges := by
  have h := Fintype.card_congr T.sides
  simpa [Side,Nat.mul_comm] using h

theorem edge_area (abh : ABH) (T : Disk) (h : T.Nonpositive) :
    T.edges≤T.boundary^2 := by
  have vertices := abh T h
  have sides := side_count T
  have euler := T.euler
  have b := T.polygon
  have sq : (T.boundary+3)^2≤4*T.boundary^2 := by
    have q := Nat.mul_self_le_mul_self (show T.boundary+3≤2*T.boundary by omega)
    nlinarith
  omega

/-- An innermost closed component of a planar trivalent bipartite web
necessarily has an elliptic bounded face. The exterior face is omitted
from the list and may have arbitrary length. The inputs are Euler's
sphere formula, the trivalent incidence count, and the face-handshake
identity. Together with the removal of vertex-free circles this rules
out FKK's bubbled diskoids for non-elliptic webs. -/
theorem closed_component_face (v e outer : ℕ) (inner : List ℕ)
    (euler : v+inner.length+1=e+2) (trivalent : 3*v=2*e)
    (handshake : inner.sum+outer=2*e) : ∃ k∈inner,k<6 := by
  by_contra! none
  have total (xs : List ℕ) (h : ∀k∈xs,6≤k) : 6*xs.length≤xs.sum := by
    induction xs with
    | nil => simp
    | cons k xs ih =>
      have head := h k (by simp)
      have rest := ih (fun t ht=>h t (by simp [ht]))
      simp only [List.length_cons,List.sum_cons,Nat.mul_add,Nat.mul_one]
      omega
  have := total inner none
  omega

/-- Connected web components, in the planar dual coordinates of
Fontaine–Kamnitzer–Kuperberg §3.3. An arc has two ports and no triangle.
All other connected components have the triangulated dual disk, with one
triangle per trivalent vertex. Their boundaries are the pieces obtained
by splitting the full diskoid at cut vertices. -/
inductive Component where
  | arc
  | trivalent (T : Disk) (flat : T.Nonpositive)

def Component.ports : Component → ℕ
  | .arc => 2
  | .trivalent T _ => T.boundary

def Component.edges : Component → ℕ
  | .arc => 1
  | .trivalent T _ => T.edges

def Component.sites : Component → ℕ
  | .arc => 0
  | .trivalent T _ => T.triangles

def Component.endEdge (c : Component) : Fin c.ports → Fin c.edges := by
  cases c with
  | arc => exact fun _ => (0 : Fin 1)
  | trivalent T _ => exact fun i => (T.sides (.inl i)).1

def Component.flag (c : Component) : Fin c.sites → Fin 3 → Fin c.edges := by
  cases c with
  | arc => exact fun i => Fin.elim0 i
  | trivalent T _ => exact fun f j => (T.sides (.inr (f,j))).1

structure Web where
  count : ℕ
  piece : Fin count → Component
  /-- Global ordering of actual ports, including interleaved lists of components. -/
  order : (Σ i, Fin (piece i).ports) ≃ Fin (∑ i, (piece i).ports)
  /-- Source/sink orientation at each vertex and sign of each boundary port. -/
  negative : (Σ i, Fin (piece i).ports) → Bool
  sink : (Σ i, Fin (piece i).sites) → Bool

abbrev Web.Port (W : Web) := Σ i, Fin (W.piece i).ports
abbrev Web.Edge (W : Web) := Σ i, Fin (W.piece i).edges
abbrev Web.Site (W : Web) := Σ i, Fin (W.piece i).sites

def Web.legs (W : Web) := Fintype.card W.Port
def Web.allPositive (W : Web) := ∀ p, W.negative p=false

theorem edge_budget (abh : ABH) (W : Web) :
    Fintype.card W.Edge ≤ W.legs^2 := by
  change Fintype.card (Σ i, Fin (W.piece i).edges) ≤ (Fintype.card (Σ i, Fin (W.piece i).ports))^2
  simp only [Fintype.card_sigma,Fintype.card_fin]
  let p := fun i => (W.piece i).ports
  have one (i : Fin W.count) : (W.piece i).edges≤(p i)^2 := by
    dsimp [p]
    cases W.piece i with
    | arc => decide
    | trivalent T h => exact edge_area abh T h
  have small (i : Fin W.count) : p i ≤ ∑ j, p j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  calc
    _ ≤ ∑ i, p i*(∑j, p j) := Finset.sum_le_sum fun i _ =>
      (one i).trans (by simpa [pow_two] using Nat.mul_le_mul_left (p i) (small i))
    _ = _ := by rw [←Finset.sum_mul,pow_two]

abbrev Color := Fin 3
abbrev Painting (W : Web) := W.Edge → Color

def portColor (W : Web) (a : Painting W) (p : W.Port) := a ⟨p.1,(W.piece p.1).endEdge p.2⟩

def triple (W : Web) (a : Painting W) (v : W.Site) (j : Fin 3) : Color :=
  a ⟨v.1,(W.piece v.1).flag v.2 j⟩

/-- Exterior determinant/codeterminant at v=1. The two normalizations
may differ by a sign; neither changes the absolute-value estimate. -/
def epsilon (a b c : Color) : ℤ :=
  if a=b ∨ b=c ∨ c=a then 0 else if b=a+1 then 1 else -1

def tensor (W : Web) (a : Painting W) (v : W.Site) : ℤ :=
  let t := triple W a v
  if W.sink v then epsilon (t 0) (t 1) (t 2) else epsilon (t 2) (t 1) (t 0)

def amplitude (W : Web) (a : Painting W) := ∏ v, tensor W a v

def doubled (W : Web) : ℤ :=
  ∑ a : Painting W × Painting W, if ∀ p, portColor W a.1 p=portColor W a.2 p
    then amplitude W a.1 * amplitude W a.2 else 0

theorem amplitude_bound (W : Web) (a : Painting W) : |amplitude W a| ≤ 1 := by
  rw [amplitude,Finset.abs_prod]
  apply Finset.prod_le_one
  · intro i _; exact abs_nonneg _
  · intro i _
    simp only [tensor,epsilon]
    split <;> split <;> (try split) <;> norm_num

theorem doubled_bound (abh : ABH) (W : Web) : |doubled W| ≤ (3:ℤ)^(2*W.legs^2) := by
  let f := fun a : Painting W × Painting W =>
    if ∀p, portColor W a.1 p=portColor W a.2 p then amplitude W a.1*amplitude W a.2 else 0
  have small (a) : |f a| ≤ 1 := by
    dsimp [f]
    split
    · rw [abs_mul]; exact (mul_le_mul (amplitude_bound W _) (amplitude_bound W _) (abs_nonneg _) (by decide)).trans_eq (one_mul 1)
    · norm_num
  calc
    |doubled W| ≤ ∑ a, |f a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Painting W × Painting W, (1:ℤ) := Finset.sum_le_sum fun a _ => small a
    _ = (3:ℤ)^(2*Fintype.card W.Edge) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Fintype.card_prod,
        Painting,Fintype.card_fun,Color,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      rw [←pow_add,two_mul]
    _ ≤ _ := pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_left 2 (edge_budget abh W))

end MuThree.Application.WebDiskoid
