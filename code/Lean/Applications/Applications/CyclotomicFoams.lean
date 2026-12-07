import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! Concrete simply-laced KLR generators and relations, rectangular specialization,
and the integral lowering action of Lemma 4C.1. See Rouquier §3.2.2 and
§4.4.1; LQR Proposition 3.8, its cap/cup sign table, and §3.2.1. -/
noncomputable section
namespace MuThree.Application.CyclotomicFoams

abbrev Seq (m n : ℕ) := Fin n → Fin m
structure Pair (n : ℕ) where
  left : Fin n
  right : Fin n
  next : left.val+1=right.val
deriving DecidableEq

namespace Pair
theorem distinct (s : Pair n) : s.left≠s.right := by
  intro h
  have := s.next
  rw [h] at this
  omega
def flip (s : Pair n) (j : Fin n) := Equiv.swap s.left s.right j
def swap (s : Pair n) (w : Seq m n) : Seq m n := fun j=> w (s.flip j)
@[simp] theorem swap_left (s : Pair n) (w : Seq m n) : s.swap w s.left=w s.right := by simp [swap,flip]
@[simp] theorem swap_right (s : Pair n) (w : Seq m n) : s.swap w s.right=w s.left := by simp [swap,flip]
theorem swap_other (s : Pair n) (w : Seq m n) (j : Fin n) (hl : j≠s.left) (hr : j≠s.right) :
    s.swap w j=w j := by simp [swap,flip,Equiv.swap_apply_of_ne_of_ne hl hr]
end Pair

inductive Gen (m n : ℕ) where
  | idem (w : Seq m n)
  | dot (w : Seq m n) (j : Fin n)
  | cross (w : Seq m n) (s : Pair n)

/-- ±1 coefficient of the first variable of Q_ab when the colors are joined.
A true value of edge records an oriented edge i→(i+1) in zero-based numbering. -/
def adjacent (a b : Fin m) := a.val+1=b.val ∨ b.val+1=a.val
instance (a b : Fin m) : Decidable (adjacent a b) := by unfold adjacent; infer_instance

def directed (edge : ℕ → Bool) (a b : Fin m) : Bool :=
  if a.val < b.val then edge a.val else !(edge b.val)
def signed {R : Type} [AddGroup R] (negate : Bool) (x : R) : R := if negate then -x else x

/-- A presentation at the specified multiplicities. Words outside the weight
are set to zero; the sum of all word idempotents is the unit. Dot and crossing
generators are taken on an individual word, so multiplication follows paths. -/
structure KLR {m n : ℕ} {R : Type} [Ring R] (edge : ℕ → Bool) (β : Fin m → ℕ)
    (g : Gen m n → R) : Prop where
  unit : ∑ w : Seq m n, g (.idem w) = 1
  idem (w v : Seq m n) : g (.idem w)*g (.idem v) = if w=v then g (.idem w) else 0
  weight (w : Seq m n) (a : Fin m) (mismatch : (Finset.univ.filter fun j => w j=a).card≠β a) :
    g (.idem w)=0
  dot_corner (w) (j) : g (.idem w)*g (.dot w j)*g (.idem w) = g (.dot w j)
  cross_corner (w) (s) : g (.idem (s.swap w))*g (.cross w s)*g (.idem w) = g (.cross w s)
  dots (w) (j k) : g (.dot w j)*g (.dot w k)=g (.dot w k)*g (.dot w j)
  mixed (w) (s : Pair n) (j) : g (.cross w s)*g (.dot w j) - g (.dot (s.swap w) (s.flip j))*g (.cross w s)
    = if w s.left=w s.right then
        (if j=s.left then -g (.idem w) else if j=s.right then g (.idem w) else 0) else 0
  disjoint (w) (s t : Pair n) (far : s.right.val<t.left.val ∨ t.right.val<s.left.val) :
    g (.cross (s.swap w) t)*g (.cross w s)=g (.cross (t.swap w) s)*g (.cross w t)
  quadratic (w) (s : Pair n) : g (.cross (s.swap w) s)*g (.cross w s)=
    if w s.left=w s.right then 0 else if adjacent (w s.left) (w s.right) then
      signed (directed edge (w s.left) (w s.right)) (g (.dot w s.left)-g (.dot w s.right))
    else g (.idem w)
  braid (w) (s t : Pair n) (next : s.right=t.left) :
    g (.cross (s.swap (t.swap w)) t)*g (.cross (t.swap w) s)*g (.cross w t) -
    g (.cross (t.swap (s.swap w)) s)*g (.cross (s.swap w) t)*g (.cross w s) =
      if w s.left=w t.right ∧ adjacent (w s.left) (w s.right) then
        signed (directed edge (w s.left) (w s.right)) (g (.idem w)) else 0

/- The rectangular highest weight has nonzero simple-coroot coefficient only
at r (one-based). At all other initial colors the relation has exponent zero. -/
structure Cyclo {m n : ℕ} {R : Type} [Ring R] (highest : Fin m → ℕ) (g : Gen m n → R) : Prop where
  vanish (w : Seq m n) (j : Fin n) (first : j.val=0) :
    (g (.dot w j))^(highest (w j))*g (.idem w)=0

/-- Expressions in the integer diagram generators. -/
abbrev Expr (m n : ℕ) := FreeAlgebra ℤ (Gen m n)

inductive Equation {m n : ℕ} (edge : ℕ → Bool) (β highest : Fin m → ℕ) : Expr m n → Expr m n → Prop
  | relations (x y) (valid : ∀ (R : Type) [Ring R] (g : Gen m n → R),
      KLR edge β g → Cyclo highest g → FreeAlgebra.lift ℤ g x=FreeAlgebra.lift ℤ g y) : Equation edge β highest x y

/-- Quotient by the equational theory of the displayed generators and
relations. It has their ordinary universal property. -/
abbrev Algebra {m n : ℕ} (edge : ℕ → Bool) (β highest : Fin m → ℕ) :=
  RingQuot (@Equation m n edge β highest)

def action {R : Type} [Ring R] {m n : ℕ} {edge : ℕ → Bool} {β highest : Fin m → ℕ}
    (g : Gen m n → R) (h : KLR edge β g) (cy : Cyclo highest g) : @Algebra m n edge β highest →+* R :=
  RingQuot.lift ⟨(FreeAlgebra.lift ℤ g).toRingHom,by intro x y eqn; cases eqn with | relations law => exact law R g h cy⟩

@[simp] theorem action_generator {R : Type} [Ring R] {m n : ℕ} {edge : ℕ → Bool} {β highest : Fin m → ℕ}
    (g : Gen m n → R) (h : KLR edge β g) (cy : Cyclo highest g) (a : Gen m n) :
    action g h cy (RingQuot.mkRingHom _ (FreeAlgebra.ι ℤ a))=g a := by simp [action]


section Reflection
variable {R T : Type} [Ring R] [Ring T] {m n : ℕ} (q : R →+* T) (inj : Function.Injective q)
    {edge : ℕ → Bool} {β : Fin m → ℕ} (g : Gen m n → R)

@[simp] theorem map_signed (b : Bool) (a : R) : q (signed b a)=signed b (q a) := by cases b <;> simp [signed]

include inj in
/-- Freeness of each foam Hom makes the coefficient-extension map injective.
Each rational diagram relation then gives the same integral relation for its
specified integral signed generators, including the inhomogeneous braid. -/
theorem reflect_relations (h : KLR edge β (q ∘ g)) : KLR edge β g := by
  classical
  constructor
  · apply inj; simpa [Function.comp_def] using h.unit
  · intro w v; apply inj
    by_cases same : w=v <;> simpa [Function.comp_def,same] using h.idem w v
  · intro w a mismatch; apply inj; simpa using h.weight w a mismatch
  · intro w j; apply inj; simpa using h.dot_corner w j
  · intro w s; apply inj; simpa using h.cross_corner w s
  · intro w j k; apply inj; simpa using h.dots w j k
  · intro w s j; apply inj
    by_cases c : w s.left=w s.right <;> by_cases l : j=s.left <;> by_cases r : j=s.right <;>
      simpa [apply_ite q,c,l,r,s.distinct.symm] using h.mixed w s j
  · intro w s t far; apply inj; simpa using h.disjoint w s t far
  · intro w s; apply inj
    by_cases same : w s.left=w s.right <;> by_cases near : adjacent (w s.left) (w s.right) <;>
      simpa [same,near] using h.quadratic w s
  · intro w s t next; apply inj
    by_cases correction : w s.left=w t.right ∧ adjacent (w s.left) (w s.right) <;>
      simpa [apply_ite q,correction] using h.braid w s t next
end Reflection

/-- Thickness of a slot of the rectangular highest object; this also covers
any trailing zero slots added in comparing the two slot conventions. -/
def rectangle (r : ℕ) (i : ℕ) := if i<r then 3 else 0
def mayLower (a : ℕ → ℕ) (j : ℕ) := 0<a j ∧ a (j+1)<3
def mayRaise (a : ℕ → ℕ) (j : ℕ) := a j<3 ∧ 0<a (j+1)
def coefficient (r : ℕ) (c : Fin m) := if c.val+1=r then 3 else 0

theorem first_lower (r j : ℕ) : mayLower (rectangle r) j ↔ j+1=r := by
  simp only [mayLower,rectangle]
  by_cases a : j<r <;> by_cases b : j+1<r <;> simp [a,b] <;> omega

theorem highest_weight (r j : ℕ) : ¬ mayRaise (rectangle r) j := by
  simp only [mayRaise,rectangle]
  by_cases a : j<r <;> by_cases b : j+1<r <;> simp [a,b]
  omega

theorem first_pair {r j : ℕ} (allowed : mayLower (rectangle r) j) :
    rectangle r j=3 ∧ rectangle r (j+1)=0 := by
  have hj := (first_lower _ _).mp allowed
  simp [rectangle,hj,show j<r by omega]

/-- The LQR identity of a nonexistent web vanishes. Its dot, where the
source slot has thickness three and the following slot thickness zero, is on
a single sheet. The local cubic is the ordinary (3D) dotted-facet relation
at zero deformation parameters. -/
structure Facets {m n : ℕ} {R : Type} [Ring R] (a : ℕ → ℕ) (g : Gen m n → R) where
  Sheet : Type
  dot : Sheet → R
  thin : Sheet → Prop
  cubic (s : Sheet) (hs : thin s) : dot s ^ 3 = 0
  forbidden (w : Seq m n) (j : Fin n) (first : j.val=0) :
    ¬ mayLower a (w j).val → g (.idem w)=0
  firstDot (w : Seq m n) (j : Fin n) (first : j.val=0)
      (full : a (w j).val=3) (empty : a ((w j).val+1)=0) :
      ∃s, thin s ∧ g (.dot w j)=dot s

/-- Apply the cyclotomic relation to every initial word, including the
exponent-zero cases for initial colors outside the sink. -/
theorem rectangular_cyclo {m n : ℕ} {R : Type} [Ring R] (r : ℕ)
    (g : Gen m n → R) (F : Facets (rectangle r) g) :
    Cyclo (coefficient r) g := by
  constructor
  intro w j first
  by_cases allowed : mayLower (rectangle r) (w j).val
  · have pair := first_pair allowed
    obtain ⟨s,hs,hd⟩ := F.firstDot _ _ first pair.1 pair.2
    simp only [coefficient,(first_lower _ _).mp allowed,if_pos,hd,F.cubic s hs,zero_mul]
  · rw [F.forbidden _ _ first allowed,mul_zero]

section Orientation
variable {m n : ℕ}
def flipEdge (old new : ℕ → Bool) (a b : Fin m) : Bool :=
  decide (a.val+1=b.val) && (old a.val != new a.val)
@[simp] theorem flip_same (old new : ℕ → Bool) (a : Fin m) : flipEdge old new a a=false := by simp [flipEdge]
theorem flip_distant (old new : ℕ → Bool) {a b : Fin m} (outside : ¬adjacent a b) :
    flipEdge old new a b=false ∧ flipEdge old new b a=false := by
  have h₁ : a.val+1≠b.val := fun h=>outside (Or.inl h)
  have h₂ : b.val+1≠a.val := fun h=>outside (Or.inr h)
  simp [flipEdge,h₁,h₂]

theorem change_sign (old new : ℕ → Bool) (a b : Fin m) (near : adjacent a b) :
    Bool.xor (flipEdge old new a b) (Bool.xor (flipEdge old new b a) (directed old a b))=directed new a b := by
  rcases near with near|near
  · have nt : b.val+1≠a.val := by omega
    have lt : a.val<b.val := by omega
    cases u : old a.val <;> cases v : new a.val <;> simp [flipEdge,directed,near,nt,lt,u,v]
  · have nt : a.val+1≠b.val := by omega
    have lt : ¬a.val<b.val := by omega
    cases u : old b.val <;> cases v : new b.val <;> simp [flipEdge,directed,near,nt,lt,u,v]

variable {R : Type} [Ring R]
theorem signed_product (u v : Bool) (a b : R) : signed u a * signed v b = signed (Bool.xor u v) (a*b) := by
  cases u <;> cases v <;> simp [signed]
theorem signed_nested (u v : Bool) (a : R) : signed u (signed v a) = signed (Bool.xor u v) a := by
  cases u <;> cases v <;> simp [signed]
theorem signed_difference (b : Bool) (x y : R) : signed b x - signed b y = signed b (x-y) := by
  cases b <;> simp [signed]
  abel
@[simp] theorem signed_zero (b : Bool) : signed b (0:R)=0 := by cases b <;> simp [signed]

def reorient (old new : ℕ → Bool) (g : Gen m n → R) : Gen m n → R
  | .cross w s => signed (flipEdge old new (w s.left) (w s.right)) (g (.cross w s))
  | a => g a

private theorem far_flips (w : Seq m n) (s t : Pair n)
    (far : s.right.val<t.left.val ∨ t.right.val<s.left.val) :
    s.swap w t.left=w t.left ∧ s.swap w t.right=w t.right ∧
    t.swap w s.left=w s.left ∧ t.swap w s.right=w s.right := by
  have hs := s.next
  have ht := t.next
  repeat' constructor
  all_goals apply Pair.swap_other <;> intro eqn <;> have := congrArg Fin.val eqn <;> omega

private theorem braid_words (w : Seq m n) (s t : Pair n) (next : s.right=t.left) :
    (s.swap (t.swap w) t.left=w s.left ∧ s.swap (t.swap w) t.right=w s.right) ∧
    (t.swap w s.left=w s.left ∧ t.swap w s.right=w t.right) ∧
    (t.swap (s.swap w) s.left=w s.right ∧ t.swap (s.swap w) s.right=w t.right) ∧
    (s.swap w t.left=w s.left ∧ s.swap w t.right=w t.right) := by
  have hs := s.next
  have ht := t.next
  have hn := congrArg Fin.val next
  have d₁ : s.left ≠ t.left := by intro eqn; have := congrArg Fin.val eqn; omega
  have d₂ : s.left ≠ t.right := by intro eqn; have := congrArg Fin.val eqn; omega
  have d₃ : s.right ≠ t.right := by intro eqn; have := congrArg Fin.val eqn; omega
  have ts (f : Seq m n) : t.swap f s.left=f s.left := t.swap_other _ _ d₁ d₂
  have st (f : Seq m n) : s.swap f t.right=f t.right := s.swap_other _ _ d₂.symm d₃.symm
  have tmid (f : Seq m n) : t.swap f s.right=f t.right := by rw [next,Pair.swap_left]
  have smid (f : Seq m n) : s.swap f t.left=f s.left := by rw [←next,Pair.swap_right]
  simp only [ts,st,tmid,smid,Pair.swap_left,Pair.swap_right]
  simp [next]

/-- Reversing any subset of the type-A edges negates just one ordered crossing
for each edge reversed. The two cubic braid products acquire the same three
crossing signs; their potential correction acquires precisely the new Q sign. -/
theorem reorient_relations (old new : ℕ → Bool) (β : Fin m → ℕ) (g : Gen m n → R)
    (h : KLR old β g) : KLR new β (reorient old new g) := by
  constructor
  · exact h.unit
  · exact h.idem
  · exact h.weight
  · exact h.dot_corner
  · intro w s
    cases bit : flipEdge old new (w s.left) (w s.right) <;> simp [reorient,signed,bit,h.cross_corner w s]
  · exact h.dots
  · intro w s j
    by_cases same : w s.left=w s.right
    · simpa only [reorient,same,flip_same,signed,Bool.false_eq_true,if_false] using h.mixed w s j
    · have rel := h.mixed w s j
      rw [if_neg same] at rel
      cases bit : flipEdge old new (w s.left) (w s.right) <;> simp [reorient,signed,bit,same] <;> grind
  · intro w s t far
    obtain ⟨a,b,c,d⟩ := far_flips w s t far
    simp only [reorient,a,b,c,d,signed_product,h.disjoint w s t far,Bool.xor_comm]
  · intro w s
    simp only [reorient,Pair.swap_left,Pair.swap_right,signed_product,h.quadratic w s]
    by_cases same : w s.left=w s.right
    · simp [same]
    · simp only [if_neg same]
      by_cases near : adjacent (w s.left) (w s.right)
      · simp only [if_pos near,signed_nested]
        congr 1
        rw [←change_sign old new _ _ near]
        cases flipEdge old new (w s.left) (w s.right) <;> cases flipEdge old new (w s.right) (w s.left) <;> simp
      · obtain ⟨fa,fb⟩ := flip_distant old new near
        simp [near,fa,fb,signed]
  · intro w s t next
    obtain ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,g₁,g₂⟩ := braid_words w s t next
    have middle : w t.left=w s.right := by rw [next]
    simp only [reorient,a,b,c,d,e,f,g₁,g₂,middle,signed_product]
    have permute (u v z : Bool) : ((u ^^ v) ^^ z)=((z ^^ v) ^^ u) := by cases u <;> cases v <;> cases z <;> rfl
    rw [permute (flipEdge old new (w s.left) (w s.right)) (flipEdge old new (w s.left) (w t.right))
      (flipEdge old new (w s.right) (w t.right)),signed_difference,h.braid w s t next]
    by_cases correction : w s.left=w t.right ∧ adjacent (w s.left) (w s.right)
    · simp only [←correction.1,flip_same,correction.2,and_true,if_pos,signed_nested]
      congr 1
      rw [←change_sign old new _ _ correction.2]
      cases flipEdge old new (w s.left) (w s.right) <;> cases flipEdge old new (w s.right) (w s.left) <;> simp
    · simp [correction]
end Orientation


/-- Proposition 3.8, sign table (3.31) in arXiv:1212.6076. Rows use
(N_i,λ_i)=(a+b,b−a); for clockwise turns the listed weight is negated.
A missing entry gives the zero diagram. -/
def turnRows : List (ℕ × ℤ) := [(3,1),(2,0),(4,0),(1,-1),(3,-1),(5,-1),(2,-2),(4,-2),(3,-3)]
def turnMinus (cup clockwise : Bool) : List (ℕ × ℤ) := match cup,clockwise with
  | false,false => [(3,1),(4,0),(5,-1)]
  | false,true => [(3,1),(2,0),(4,0),(3,-1),(5,-1),(4,-2)]
  | true,false => [(4,0),(3,-1),(5,-1),(2,-2),(4,-2),(3,-3)]
  | true,true => [(5,-1),(4,-2),(3,-3)]
def turnSign (cup clockwise : Bool) (a b : Fin 4) : ℤ :=
  let weight := if clockwise then (a.val:ℤ)-b.val else (b.val:ℤ)-a.val
  let data := (a.val+b.val,weight)
  if data∈turnRows then (if data∈turnMinus cup clockwise then -1 else 1) else 0

theorem turn_support : ∀ cup cw a b, turnSign cup cw a b≠0 ↔
    (if cw then a.val<3 ∧ 0<b.val else 0<a.val ∧ b.val<3) := by decide
theorem integral_signs : ∀ cup cw a b, turnSign cup cw a b ∈ ([0,-1,1] : List ℤ) := by decide

def toSink (r i : ℕ) : Bool := decide (i+1<r)

/-- Integral representation of the r-centered cyclotomic presentation.
The only ordinary KLR check supplied is LQR's original equioriented action
on the rationalized elementary foams. All reorientation signs, integral
relations and the rectangular cyclotomic relation are conclusions. -/
def rectangular_action {m n : ℕ} {R T : Type} [Ring R] [Ring T] (r : ℕ) (β : Fin m → ℕ)
    (q : R →+* T) (injective : Function.Injective q)
    (g : Gen m n → R) (rational : KLR (fun _=>false) β (q ∘ g))
    (facet : Facets (rectangle r) g) : @Algebra m n (toSink r) β (coefficient r) →+* R := by
  let f := reorient (fun _=>false) (toSink r) g
  have h := reorient_relations _ (toSink r) β g (reflect_relations q injective g rational)
  have cy := rectangular_cyclo r g facet
  exact action f h ⟨cy.vanish⟩

end MuThree.Application.CyclotomicFoams
