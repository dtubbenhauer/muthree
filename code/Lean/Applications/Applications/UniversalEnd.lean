import Applications.UniversalFoam

/-! In degree zero the common free graded basis identifies every
ordinary endomorphism with a unique universal lift, in arbitrary rank. -/
noncomputable section
namespace MuThree.Application.UniversalFoam

def constantEntry {r : ℤ→ℕ} (v : Fin (r 0)→ℤ) (k : Key r) : Parameters :=
  if h : k.1=0 then MvPolynomial.C (v (h ▸ k.2)) else 0

def constantVector {r : ℤ→ℕ} (v : Fin (r 0)→ℤ) : Vector r := by
  classical
  apply Finsupp.onFinset (Finset.univ.image (fun j : Fin (r 0)=>(⟨0,j⟩:Key r))) (constantEntry v)
  rintro ⟨d,j⟩ h
  by_cases hd : d=0
  · subst d; exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  · simp [constantEntry,hd] at h

theorem entry {r : ℤ→ℕ} (v : Fin (r 0)→ℤ) (k : Key r) : constantVector v k=constantEntry v k := rfl

theorem constants_smul {r : ℤ→ℕ} (v : Fin (r 0)→ℤ) (a : ℤ) : constantVector (a • v)=a • constantVector v := by
  ext1 k
  rw [Finsupp.smul_apply,entry,entry]
  rcases k with ⟨d,i⟩
  by_cases h : d=0
  · subst d; simp [constantEntry,zsmul_eq_mul,Pi.smul_apply]
  · simp [constantEntry,h]

/-- Arbitrary-rank base change is faithful on the homogeneous degree-zero
fiber whenever the ordinary degree distribution vanishes below zero. -/
theorem unique_constants {r : ℤ→ℕ} (neg : ∀d<0,r d=0) (x : Vector r) (h : Homogeneous x 0) :
    x=constantVector (constantAt x) := by
  ext k m
  rcases k with ⟨d,i⟩
  rw [entry]
  by_cases hd : d=0
  · subst d
    change _=MvPolynomial.coeff m (MvPolynomial.C (constantAt x i))
    rw [MvPolynomial.coeff_C]
    by_cases hm : m=0
    · subst m; simp [constantAt]
    · have pos : 0<weight m := Nat.pos_of_ne_zero (fun z=>hm ((weight_zero m).mp z))
      have van:=h ⟨0,i⟩ m (by simp;omega)
      simp [van,hm,Ne.symm hm]
  · have pos : 0<d := by
      by_contra b
      have z:=neg d (by omega)
      have := i.isLt; omega
    simp only [constantEntry,dif_neg hd,MvPolynomial.coeff_zero]
    exact h ⟨d,i⟩ m (by dsimp;omega)

/-- Lift a divisor of an ordinary endomorphism through the origin in
degree zero. The colored compartment can specialize all universal
vectors, regardless of grading, without a choice of ordinary lift. -/
theorem lift_divisor {r : ℤ→ℕ} (neg : ∀d<0,r d=0) (x : Vector r) (h : Homogeneous x 0)
    (a : ℤ) (v : Fin (r 0)→ℤ) (origin : constantAt x=a • v) : x=a • constantVector v := by
  rw [unique_constants neg x h,origin,constants_smul]

end MuThree.Application.UniversalFoam
