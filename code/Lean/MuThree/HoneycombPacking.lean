import MuThree.HoneycombGeometry

namespace MuThree.Honeycomb

/-- Axial-coordinate periodic face coloring of the entire infinite lattice. -/
def faceColor (x : Axial) : Color :=
  ⟨((x.1+2*x.2)%3).toNat,by omega⟩

def neighbor (p : Axial) : Fin 6 → Axial := fun i =>
  let ds : Array (Int × Int) := #[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
  let d := ds[i.val]'i.isLt
  (p.1+d.1,p.2+d.2)

theorem neighbor_color (p : Axial) (i : Fin 6) :
    faceColor (neighbor p i) = faceColor p + legColor i := by
  rcases six i with rfl|rfl|rfl|rfl|rfl|rfl <;> apply Fin.ext
  · change (((p.1+(1))+2*(p.2+(0)))%3).toNat = (((p.1+2*p.2)%3).toNat+1)%3
    omega
  · change (((p.1+(0))+2*(p.2+(1)))%3).toNat = (((p.1+2*p.2)%3).toNat+2)%3
    omega
  · change (((p.1+(-1))+2*(p.2+(1)))%3).toNat = (((p.1+2*p.2)%3).toNat+1)%3
    omega
  · change (((p.1+(-1))+2*(p.2+(0)))%3).toNat = (((p.1+2*p.2)%3).toNat+2)%3
    omega
  · change (((p.1+(0))+2*(p.2+(-1)))%3).toNat = (((p.1+2*p.2)%3).toNat+1)%3
    omega
  · change (((p.1+(1))+2*(p.2+(-1)))%3).toNat = (((p.1+2*p.2)%3).toNat+2)%3
    omega
where six (i : Fin 6) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by revert i; decide

/-- Edge joining the centers of two adjacent faces in the dual crosses
the primal edge colored by the third color. -/
def edgeColor (x y : Axial) := missing (faceColor x) (faceColor y)

theorem periodic_coloring_vertex (x : Axial) (i : Fin 6) :
    let y := neighbor x i
    let z := neighbor x (i+1)
    distinct3 (edgeColor x y) (edgeColor y z) (edgeColor z x) = true := by
  dsimp only
  simp only [edgeColor,neighbor_color]
  have cyclic_vertex : ∀ (c : Color) (j : Fin 6),
    distinct3 (missing c (c+legColor j))
      (missing (c+legColor j) (c+legColor (j+1)))
      (missing (c+legColor (j+1)) c) = true := by decide
  exact cyclic_vertex (faceColor x) i

/-- After choosing a basis for a rank-one projector and its complement
in a 21-dimensional local coloring space, its diagonal entries are exactly
the indicator of index zero. A tensor-basis index records all local choices. -/
def selects {k : Nat} (mask : Fin k → Bool) (x : Fin k → Fin 21) : Prop :=
  ∀ j, mask j = decide (x j = 0)

def witness {k : Nat} (mask : Fin k → Bool) (j : Fin k) : Fin 21 :=
  if mask j then 0 else 1

theorem all_sectors_survive {k : Nat} (mask : Fin k → Bool) : ∃ x, selects mask x := by
  refine ⟨witness mask,?_⟩
  intro j
  cases h : mask j <;> simp [witness,h]

theorem sector_orthogonal {k : Nat} {a b : Fin k → Bool} (h : a≠b) (x : Fin k → Fin 21)
    (ha : selects a x) (hb : selects b x) : False :=
  h (funext fun j => (ha j).trans (hb j).symm)

private theorem sum_le (xs : List Nat) (b : Nat) (h : ∀ x∈xs, x≤b) : xs.sum ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have tail := ih (fun y hy => h y (by simp [hy]))
    simp [Nat.succ_mul]; omega

/-- Pigeonhole estimate for the multiplicities of shifted canonical
labels. `loss` is any bound in bits on the number of different shifts
and labels. The conclusion keeps the full exponential numerator. -/
theorem large_coordinate (multiplicities : List Nat) (k loss : Nat) (small : loss ≤ k)
    (summands : 2^k ≤ multiplicities.sum) (labels : multiplicities.length ≤ 2^loss) :
    ∃ m ∈ multiplicities, 2^(k-loss) ≤ m := by
  apply Classical.byContradiction
  intro h
  have bound (x : Nat) (hx : x∈multiplicities) : x ≤ 2^(k-loss)-1 := by
    by_cases high : 2^(k-loss) ≤ x
    · exact False.elim (h ⟨x,hx,high⟩)
    · omega
  have hi := Nat.le_trans (sum_le _ _ bound) (Nat.mul_le_mul_right _ labels)
  have pos : 0 < 2^(k-loss) := Nat.two_pow_pos _
  have strict := Nat.mul_lt_mul_of_pos_left (show 2^(k-loss)-1 < 2^(k-loss) by omega) (Nat.two_pow_pos loss)
  rw [←Nat.pow_add,show loss+(k-loss)=k by omega] at strict
  omega

end MuThree.Honeycomb
