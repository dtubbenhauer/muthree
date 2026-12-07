import MuThree.Honeycomb

namespace MuThree.Honeycomb

/-- Cyclic order around the central hexagon. -/
def prevSide (i : Fin 6) : Fin 6 := i+5
def legColor (i : Fin 6) : Color := if i.val%2=0 then 1 else 2

def AllVerticesFit (c : Fin 6 → Petal) : Prop :=
  ∀ i, fits (c (prevSide i)) (c i) (legColor i) = true

def around (g : Fin 6 → Side) : List Side := [g 0,g 1,g 2,g 3,g 4,g 5]
def restored (g : Fin 6 → Side) (i : Fin 6) : Petal :=
  restore (g (prevSide i)) (g i) (legColor i)

private theorem six_cases (i : Fin 6) :
    i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by
  revert i; decide

theorem around_mem (g : Fin 6 → Side) :
    around g ∈ flower ↔ ∀ i, allowed (g (prevSide i)) (g i) (legColor i) = true := by
  unfold around
  rw [flower_complete]
  constructor
  · intro h i
    obtain ⟨h1,h2,h3,h4,h5,h0⟩ := h
    rcases six_cases i with rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  · intro h
    exact ⟨h 1,h 2,h 3,h 4,h 5,h 0⟩

theorem full_restriction (c : Fin 6 → Petal) (h : AllVerticesFit c) :
    around (reduce ∘ c) ∈ flower ∧ restored (reduce ∘ c) = c := by
  have parts (i : Fin 6) := restrict_fits _ _ _ (outer_continues (h (prevSide i))) (h i)
  exact ⟨(around_mem _).mpr (fun i => (parts i).1),funext (fun i => (parts i).2)⟩

theorem full_extension (g : Fin 6 → Side) (h : around g ∈ flower) :
    AllVerticesFit (restored g) ∧ reduce ∘ restored g = g := by
  constructor
  · intro i
    exact fits_restore _ _ _ _ _ ((around_mem g).mp h i)
  · funext i
    rfl

private theorem extension_length {f p : Side} {l : Color} {legs : List Color} {w : List Side}
    (h : admissible f p l legs w) : w.length = legs.length := by
  induction legs generalizing w p with
  | nil => cases w <;> simp_all [admissible]
  | cons a as ih =>
    cases w with
    | nil => contradiction
    | cons t ts => exact congrArg (·+1) (ih h.2)

private theorem around_eq_ofFn (g : Fin 6 → Side) : around g = List.ofFn g := by
  simp [around,List.ofFn_succ]

private theorem around_injective (g f : Fin 6 → Side) (h : around g = around f) : g = f := by
  simp [around] at h
  funext i
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := h
  rcases six_cases i with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

private theorem around_of_membership (w : List Side) (hw : w ∈ flower) :
    ∃ g, around g = w := by
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hj
  have len := extension_length ((extensions_complete ..).mp hv)
  have size : (j::v).length = 6 := by simp at len; simp [len]
  let g : Fin 6 → Side := fun i => (j :: v)[i.val]'(by rw [size]; exact i.isLt)
  refine ⟨g,?_⟩
  rw [around_eq_ofFn]
  apply List.ext_getElem
  · simpa using size.symm
  · intro i h1 h2
    simp only [List.getElem_ofFn]
    rfl

/-- Literal bijection between the 21 entries enumerated in the file and
the colorings of all 30 interior edges with the twelve fixed boundary legs. -/
theorem full_flower_census :
    flower.length = 21 ∧ flower.Nodup ∧
    ∀ w, w ∈ flower ↔ ∃ c : Fin 6 → Petal,
      (AllVerticesFit c ∧ around (reduce ∘ c) = w) ∧
      ∀ c', AllVerticesFit c' → around (reduce ∘ c') = w → c'=c := by
  refine ⟨periodic_flower_count.1,periodic_flower_count.2,?_⟩
  intro w
  constructor
  · intro hw
    obtain ⟨g,rfl⟩ := around_of_membership w hw
    obtain ⟨fit,inv⟩ := full_extension _ hw
    refine ⟨restored g,⟨fit,by rw [inv]⟩,?_⟩
    intro c hc he
    rw [←(full_restriction _ hc).2,around_injective _ _ he]
  · rintro ⟨c,⟨hc,rfl⟩,_⟩
    exact (full_restriction _ hc).1

/-- Each center lies on the 4ℤ² grid in the axial disk. The explicit square
of centers uses (r+1)² disjoint seven-hexagon disks when 8r+2≤L. -/
abbrev Axial := Int × Int
def center (i j : Nat) : Axial := (4*i,4*j)
def touches (c f : Axial) : Prop :=
  -1 ≤ f.1-c.1 ∧ f.1-c.1 ≤ 1 ∧ -1 ≤ f.2-c.2 ∧ f.2-c.2 ≤ 1 ∧
  -1 ≤ (f.1-c.1)+(f.2-c.2) ∧ (f.1-c.1)+(f.2-c.2) ≤ 1
def inDisk (L : Nat) (f : Axial) : Prop :=
  -(L:Int) ≤ f.1 ∧ f.1 ≤ L ∧ -(L:Int) ≤ f.2 ∧ f.2 ≤ L ∧
  -(L:Int) ≤ f.1+f.2 ∧ f.1+f.2 ≤ L

theorem centers_interior {r L : Nat} (hr : 8*r+2 ≤ L)
    (i j : Fin (r+1)) (f : Axial) (h : touches (center i j) f) : inDisk L f := by
  have hi := i.isLt
  have hj := j.isLt
  simp [touches,center] at h
  unfold inDisk
  omega

/-- Even adjacent cells cannot lie in distinct packed flowers. -/
theorem packing_separation (i j k l : Nat) (x y : Axial)
    (hx : touches (center i j) x) (hy : touches (center k l) y)
    (adj : touches x y) : i=k ∧ j=l := by
  simp [touches,center] at *
  omega

end MuThree.Honeycomb
