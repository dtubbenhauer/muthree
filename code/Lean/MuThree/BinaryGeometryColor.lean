import MuThree.BinaryGeometryMinimal

/-! The trivalent ends of the chords have opposite colors. Alternating
around each upper and lower segment extends these colors across every
ordinary edge, including both end cells and consecutive hexagon insertions. -/

namespace MuThree.BinaryGeometry.Minimal
open BinaryRail Block Role

def blockColor (b : Block) : Role → Bool
  | source => true
  | target => false
  | bend j =>
    match b with
    | .leftCap | .rightCap => j % 2 == 0
    | .hexagon => j % 2 == 1
    | .rung => j == 0

private def paints (χ : Site → Bool) (i : Nat) : List Block → Prop
  | [] => True
  | b::bs => (∀ r, χ (i,r) = blockColor b r) ∧ paints χ (i+1) bs

private theorem paint_congr (χ ψ : Site → Bool) (i : Nat) (bs : List Block)
    (eq : ∀ j r, i ≤ j → χ (j,r) = ψ (j,r)) (h : paints χ i bs) : paints ψ i bs := by
  induction bs generalizing i with
  | nil => trivial
  | cons b bs ih =>
    refine ⟨fun r => ?_, ih (i+1) (fun j r hj => eq j r (by omega)) h.2⟩
    rw [←eq i r (by omega)]
    exact h.1 r

private theorem paint_exists (i : Nat) (bs : List Block) : ∃ χ, paints χ i bs := by
  induction bs generalizing i with
  | nil => exact ⟨fun _ => false, trivial⟩
  | cons b bs ih =>
    obtain ⟨χ,h⟩ := ih (i+1)
    let ψ : Site → Bool := fun v => if v.1=i then blockColor b v.2 else χ v
    refine ⟨ψ, fun r => by simp [ψ], paint_congr χ ψ (i+1) bs ?_ h⟩
    intro j r hj
    simp [ψ,show j ≠ i by omega]

/-- The initial bit is the color just preceding the list. The final bit
is the color reached after all its edges have been traversed. -/
private def alt (χ : Site → Bool) (a b : Bool) : List Site → Prop
  | [] => a=b
  | v::vs => χ v = !a ∧ alt χ (χ v) b vs

private theorem alt_append (χ : Site → Bool) (xs ys : List Site) (a b c : Bool)
    (hx : alt χ a b xs) (hy : alt χ b c ys) : alt χ a c (xs++ys) := by
  induction xs generalizing a with
  | nil => change a=b at hx; subst a; exact hy
  | cons x xs ih => exact ⟨hx.1,ih (χ x) hx.2⟩

private theorem alt_reverse (χ : Site → Bool) (xs : List Site) (a b : Bool)
    (h : alt χ a b xs) : alt χ (!b) (!a) xs.reverse := by
  induction xs generalizing a with
  | nil => change a=b at h; simp [alt,h]
  | cons x xs ih =>
    rw [List.reverse_cons]
    apply alt_append _ _ _ _ (!(χ x)) _ (ih _ h.2)
    simp [alt,h.1]

private theorem upper_block (χ : Site → Bool) (b : Block) (i : Nat)
    (paint : ∀ r, χ (i,r)=blockColor b r) (h : b ≠ leftCap) :
    alt χ false false (tagged i (upper b)) := by
  cases b <;> simp_all [upper,tagged,alt,blockColor]

private theorem lower_block (χ : Site → Bool) (b : Block) (i : Nat)
    (paint : ∀ r, χ (i,r)=blockColor b r) (h : b ≠ leftCap) :
    alt χ true true (tagged i (lower b)) := by
  cases b <;> simp_all [lower,tagged,alt,blockColor]

private theorem tracks_alternate (χ : Site → Bool) (i : Nat) (bs : List Block)
    (h : paints χ i bs) (right : ∀ b ∈ bs, b ≠ leftCap) :
    alt χ false false (along upper i bs) ∧ alt χ true true (along lower i bs) := by
  induction bs generalizing i with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih =>
    obtain ⟨up,low⟩ := ih (i+1) h.2 (fun b hb => right b (by simp [hb]))
    have ne := right b (by simp)
    exact ⟨alt_append χ _ _ false false false (upper_block χ b i h.1 ne) up,
           alt_append χ _ _ true true true (lower_block χ b i h.1 ne) low⟩

private theorem tail_no_left (word : List Move) : ∀ b ∈ tailBlocks word, b ≠ leftCap := by
  intro b hb
  obtain h | h := List.mem_append.mp hb
  · obtain ⟨m,_,rfl⟩ := List.mem_map.mp h
    cases m <;> decide
  · have eq : b = .rightCap := by simpa using h
    simp [eq]

private theorem boundary_bipartite (χ : Site → Bool) (v here : Site) (vs : List Site)
    (colors : alt χ (χ here) (!(χ v)) vs) :
    ∀ e ∈ perimeter v here vs, χ e.1 ≠ χ e.2 := by
  induction vs generalizing here with
  | nil =>
    change χ here = !(χ v) at colors
    intro e he
    have eq : e=(here,v) := by simpa [perimeter] using he
    rw [eq]
    simp [colors]
  | cons x xs ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | ht
    · have c := colors.1
      simp [c]
    · exact ih x colors.2 _ ht

private theorem chords_bipartite (χ : Site → Bool) (i : Nat) (bs : List Block)
    (h : paints χ i bs) : ∀ e ∈ chords i bs, χ e.1 ≠ χ e.2 := by
  induction bs generalizing i with
  | nil => simp [chords]
  | cons b bs ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | ht
    · simp [h.1,blockColor]
    · exact ih _ h.2 e ht

theorem polygon_bipartite (word : List Move) :
    ∃ χ : Site → Bool, ∀ e ∈ polygon word, χ e.1 ≠ χ e.2 := by
  let bs := tailBlocks word
  obtain ⟨χ,h⟩ := paint_exists 0 (leftCap::bs)
  obtain ⟨up,low⟩ := tracks_alternate χ 1 bs h.2 (tail_no_left word)
  have left : alt χ false true (tagged 0 (lower leftCap)) := by
    simp [lower,tagged,alt,h.1,blockColor]
  have bottom := alt_append χ _ _ false true true left low
  have full : alt χ false true (rest word) := by
    apply alt_append χ _ _ false false true up
    exact alt_reverse χ _ false true bottom
  have initial : χ start = false := h.1 target
  refine ⟨χ,?_⟩
  intro e he
  rcases List.mem_append.mp he with hp | hc
  · apply boundary_bipartite χ start start (rest word) _ e hp
    simpa [initial] using full
  · exact chords_bipartite χ 0 _ h e hc

end MuThree.BinaryGeometry.Minimal
