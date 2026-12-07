import MuThree.BinaryGeometryColor

/-! ## The cell cycles and the across-edges of the truncated dual

A dart is an oriented side on the boundary of a polygon cell (the rim
counts as a cell in the closed map). A hub of the web is one such dart.
The three half-edges at that hub run to the opposite incidence of the
side, the next hub on the cell, and the previous one. Computing the face
permutation gives the polygon-cell faces and the alternating corner faces.
-/

namespace MuThree.BinaryGeometry.Web

structure SideMap (D V : Type) where
  reverse : D → D
  next : D → D
  prev : D → D
  tail : D → V
  reverse_reverse (d) : reverse (reverse d) = d
  prev_next (d) : prev (next d) = d
  next_prev (d) : next (prev d) = d
  endpoint (d) : tail (next d) = tail (reverse d)

inductive Port where
  | across | forward | backward
  deriving DecidableEq, Repr

abbrev HalfEdge (D : Type) := D × Port

def turn : Port → Port
  | .across => .backward
  | .backward => .forward
  | .forward => .across

/-- The actual three half-edges incident to each web vertex. -/
def star (d : D) : List (HalfEdge D) := [(d,.across),(d,.backward),(d,.forward)]

theorem star_trivalent (d : D) :
    (star d).length = 3 ∧ (star d).Nodup ∧ ∀ h : HalfEdge D, h ∈ star d ↔ h.1=d := by
  constructor
  · rfl
  constructor
  · simp [star]
  · rintro ⟨v,p⟩
    cases p <;> simp [star]

def SideMap.partner (m : SideMap D V) : HalfEdge D → HalfEdge D
  | (d,.across) => (m.reverse d,.across)
  | (d,.forward) => (m.next d,.backward)
  | (d,.backward) => (m.prev d,.forward)

theorem partner_involution (m : SideMap D V) (h : HalfEdge D) :
    m.partner (m.partner h) = h := by
  obtain ⟨d,p⟩ := h
  cases p <;> simp [SideMap.partner,m.reverse_reverse,m.prev_next,m.next_prev]

def SideMap.faceStep (m : SideMap D V) (h : HalfEdge D) : HalfEdge D :=
  let opposite := m.partner h
  (opposite.1, turn opposite.2)

def SideMap.cornerStep (m : SideMap D V) (d : D) := m.prev (m.reverse d)

def iter (f : X → X) : Nat → X → X
  | 0, x => x
  | n+1,x => f (iter f n x)

theorem cell_walk (m : SideMap D V) (n : Nat) (d : D) :
    iter m.faceStep n (d,.forward) = (iter m.next n d,.forward) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iter,ih,SideMap.faceStep,SideMap.partner,turn]

theorem corner_walk (m : SideMap D V) (n : Nat) (d : D) :
    iter m.faceStep (2*n) (d,.across) = (iter m.cornerStep n d,.across) ∧
      iter m.faceStep (2*n+1) (d,.across) = (m.reverse (iter m.cornerStep n d),.backward) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Nat.mul_succ]
    simp only [iter, ih.1]
    exact ⟨rfl,rfl⟩

/-- After one face step the third kind of half-edge is already on an
alternating corner walk. Thus the two walk formulas exhaust all faces. -/
theorem all_face_walks (m : SideMap D V) (h : HalfEdge D) :
    (∃ d, h=(d,.forward)) ∨ (∃ d, h=(d,.across)) ∨
      (∃ d, h=(d,.backward) ∧ m.faceStep h=(m.prev d,.across)) := by
  obtain ⟨d,p⟩ := h
  cases p <;> simp [SideMap.faceStep,SideMap.partner,turn]

/-- A face is counted at its first return. -/
def Period (f : X → X) (x : X) (n : Nat) : Prop :=
  0<n ∧ iter f n x=x ∧ ∀ k, 0<k → k<n → iter f k x≠x

theorem cell_period (m : SideMap D V) (d : D) (n : Nat) :
    Period m.faceStep (d,.forward) n ↔ Period m.next d n := by
  simp [Period,cell_walk]

theorem corner_period (m : SideMap D V) (d : D) (n : Nat)
    (p : Period m.cornerStep d n) : Period m.faceStep (d,.across) (2*n) := by
  obtain ⟨hn,repeatAt,first⟩ := p
  refine ⟨by omega, ?_, ?_⟩
  · rw [(corner_walk m n d).1, repeatAt]
  · intro k hk hkn
    by_cases even : k%2=0
    · have eq : k=2*(k/2) := by omega
      have half := (corner_walk m (k/2) d).1
      rw [←eq] at half
      rw [half]
      exact fun same => first (k/2) (by omega) (by omega) (Prod.mk.inj same).1
    · have eq : k=2*(k/2)+1 := by omega
      have half := (corner_walk m (k/2) d).2
      rw [←eq] at half
      simp [half]

/-- The original corner labeling is constant on every alternating walk. -/
theorem corner_fixed (m : SideMap D V) (d : D) :
    m.tail (m.reverse (m.cornerStep d)) = m.tail (m.reverse d) := by
  rw [←m.endpoint (m.cornerStep d)]
  simp [SideMap.cornerStep,m.next_prev]

/-- A two-coloring of the dissection induces a two-coloring of the closed web
by the color of the starting point of the oriented side at each hub. -/
theorem lift_bipartition (m : SideMap D V) (χ : V → Bool)
    (h : ∀ d, χ (m.tail d) ≠ χ (m.tail (m.reverse d))) :
    ∃ ψ : D → Bool, ∀ e : HalfEdge D, ψ e.1 ≠ ψ (m.partner e).1 := by
  refine ⟨fun d => χ (m.tail d), ?_⟩
  rintro ⟨d,p⟩
  cases p with
  | across => exact h d
  | forward => simpa [SideMap.partner, m.endpoint] using h d
  | backward =>
    change χ (m.tail d) ≠ χ (m.tail (m.prev d))
    simpa [←m.endpoint (m.prev d),m.next_prev] using Ne.symm (h (m.prev d))

/-- Subdividing an edge twice and adding a pendant leg at each new vertex
gives a unique alternating coloring of all four new vertices. -/
theorem rim_subdivision_colors (x y : Bool) (opp : x ≠ y) :
    ∃ a b legA legB : Bool,
      x≠a ∧ a≠b ∧ b≠y ∧ a≠legA ∧ b≠legB ∧
      ∀ a' b' legA' legB' : Bool, x≠a' → a'≠b' → b'≠y → a'≠legA' → b'≠legB' →
        a'=a ∧ b'=b ∧ legA'=legA ∧ legB'=legB := by
  cases x <;> cases y <;> first | contradiction | decide

end MuThree.BinaryGeometry.Web
