import Std

/-! Sections 3E and 4F–H. These lemmas concern scalar compositions, orders
in a product, and the explicit size estimates. The specific functors out
of the integral KLR category are further geometric inputs to the argument. -/
namespace MuThree.Flags

/-- Values realized by first mapping out and then mapping back. -/
def values {U V K : Type} (scalar : U → V → K) (k : K) : Prop :=
  ∃ u v, scalar u v = k

/-- Both mixed Hom maps are onto. If the generic comparison reads the same
scalar on both sides, then exactly the same integral scalars are realized.
The embedding of the scalar ring into its fraction field is only used
through injectivity. Consequently the generated ideals agree as well. -/
theorem shared_integral_scalars {U V U₁ V₁ U₂ V₂ O K : Type}
    (u₁ : U → U₁) (v₁ : V → V₁) (u₂ : U → U₂) (v₂ : V → V₂)
    (ontoU₁ : ∀ a, ∃ u, u₁ u = a) (ontoV₁ : ∀ b, ∃ v, v₁ v = b)
    (ontoU₂ : ∀ a, ∃ u, u₂ u = a) (ontoV₂ : ∀ b, ∃ v, v₂ v = b)
    (s₁ : U₁ → V₁ → O) (s₂ : U₂ → V₂ → O) (ι : O → K)
    (inj : ∀ {x y}, ι x = ι y → x = y)
    (generic : ∀ u v, ι (s₁ (u₁ u) (v₁ v)) = ι (s₂ (u₂ u) (v₂ v))) (a : O) :
    values s₁ a ↔ values s₂ a := by
  constructor
  · rintro ⟨x,y,e⟩
    obtain ⟨u,rfl⟩ := ontoU₁ x
    obtain ⟨v,rfl⟩ := ontoV₁ y
    exact ⟨u₂ u,v₂ v,(inj (generic u v)).symm.trans e⟩
  · rintro ⟨x,y,e⟩
    obtain ⟨u,rfl⟩ := ontoU₂ x
    obtain ⟨v,rfl⟩ := ontoV₂ y
    exact ⟨u₁ u,v₁ v,(inj (generic u v)).trans e⟩

theorem unshifted_cell {s t : Int} (lower : 0 ≤ t) (middle : 0 ≤ s-t) (upper : 0 ≤ -s) :
    s = 0 ∧ t = 0 := by omega

/-- Coordinates of 1 and z in the generic product, on an integral order
with difference subgroup nℤ. -/
def orderCoordinates (n : Int) (a b : Int) : Int × Int := (a + n*b,a)

theorem order_image (n x y : Int) :
    (∃ a b, orderCoordinates n a b = (x,y)) ↔ n ∣ x-y := by
  constructor
  · rintro ⟨a,b,h⟩
    change (a+n*b,a) = (x,y) at h
    cases h
    exact ⟨b,by omega⟩
  · rintro ⟨b,h⟩
    exact ⟨y,b,Prod.ext (by change y+n*b=x; omega) rfl⟩

theorem order_basis_unique {n : Int} (nz : n ≠ 0) (a b c d : Int)
    (h : orderCoordinates n a b = orderCoordinates n c d) : a = c ∧ b = d := by
  have e := congrArg Prod.fst h
  have f := congrArg Prod.snd h
  change a + n*b = c + n*d at e
  change a = c at f
  subst c
  exact ⟨rfl,Int.eq_of_mul_eq_mul_left nz (by omega)⟩

theorem order_mul (n a b c d : Int) :
    let x := orderCoordinates n a b
    let y := orderCoordinates n c d
    (x.1*y.1,x.2*y.2) = orderCoordinates n (a*c) (a*d+b*c+n*b*d) := by
  simp only [orderCoordinates,Int.add_mul,Int.mul_add]
  simp [Int.mul_comm,Int.mul_left_comm,Int.add_assoc,Int.add_left_comm]

/-- Beta numbers of the conjugate partition, using zero-based bead indices
and the inverse permutation as residue labels (Section 4H, lines 2002–2018). -/
def bead (p d : Nat) (r : Fin d → Fin d) (i : Fin d) : Nat :=
  p * (d-1-i.val) + (r i).val

theorem bead_slide {p d : Nat} (hd : d ≤ p) (r : Fin d → Fin d) (i : Fin d) :
    bead p d r i % p = (r i).val ∧ bead p d r i / p = d-1-i.val := by
  have bound : (r i).val < p := Nat.lt_of_lt_of_le (r i).isLt hd
  simp [bead, Nat.mod_eq_of_lt bound,
        Nat.mul_add_div (show p > 0 by omega), Nat.div_eq_of_lt bound]

theorem slid_beads {p d : Nat} (hd : d ≤ p) (r : Fin d → Fin d)
    (onto : ∀ j, ∃ i, r i = j) (j : Nat) :
    (∃ i, bead p d r i % p = j) ↔ j < d := by
  constructor
  · rintro ⟨i,h⟩
    rw [(bead_slide hd r i).1] at h
    exact h ▸ (r i).isLt
  · intro hj
    obtain ⟨i,hi⟩ := onto ⟨j,hj⟩
    exact ⟨i,(bead_slide hd r i).1.trans (congrArg Fin.val hi)⟩

def triangle (d : Nat) := d*(d-1)/2

private theorem square_doubles (x : Nat) (hx : 36 ≤ x) : (x+12)*(x+12) ≤ 2*(x*x) := by
  have h := Nat.mul_le_mul_right x hx
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm x 12] 
  omega

private theorem threshold_steps (k : Nat) :
    (178+12*k)*(178+12*k) < 2*2^(14+k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h := square_doubles (178+12*k) (by omega)
    rw [show 14+(k+1) = (14+k)+1 by omega, Nat.pow_succ]
    rw [show 178+12*(k+1) = (178+12*k)+12 by omega]
    omega

/-- The numerical part of Theorem 1D.1. The bound on D is the one supplied
by the size of the aligned binary construction. Primality is unnecessary
for the comparison, including the transition at 2^14. -/
theorem james_threshold (p d : Nat) (hp : 2^14 ≤ p)
    (hd : d ≤ 12*((p-2).log2+1)-2) : d < p ∧ triangle d < p := by
  let k := (p-2).log2
  change d ≤ 12*(k+1)-2 at hd
  have pn : p-2 ≠ 0 := by omega
  have low := Nat.log2_self_le pn
  change 2^k ≤ p-2 at low
  by_cases small : k < 14
  · have dle : d ≤ 166 := by omega
    have sq := Nat.mul_le_mul dle (show d-1 ≤ 166 by omega)
    constructor
    · omega
    · unfold triangle
      omega
  · have hx := threshold_steps (k-14)
    rw [show 14+(k-14) = k by omega] at hx
    have dx : d ≤ 178+12*(k-14) := by omega
    have sq := Nat.mul_le_mul dx (show d-1 ≤ 178+12*(k-14) by omega)
    have large := Nat.mul_le_mul_right (178+12*(k-14)) (show 2 ≤ 178+12*(k-14) by omega)
    constructor
    · omega
    · unfold triangle
      omega

end MuThree.Flags
