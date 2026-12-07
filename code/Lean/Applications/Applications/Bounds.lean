import Applications.Comparison
import MuThree.AffineMain

noncomputable section
namespace MuThree.Application
open Guralnick Cohomology Affine Affine.Windows

/-- The paper's three numeric lower bounds, with explicit constants replacing
both asymptotic losses. Each row states a degree range and a lower bound
for the supplied observable. -/
def FirstRow (m : ℕ) (d : ℕ) (x : ℕ) :=
  1≤d ∧ d≤2*(m*(m-1)+(m-2)^2)+m*(2*m+1) ∧
  2^(Affine.triangular (m-3)-(2*m+1)*((2*m+1).log2+1)) ≤ x

def SecondRow (m r C d x : ℕ) :=
  1≤d ∧ d≤C*(m*m) ∧ 2^(m*m-m*m/r) ≤ x

def ThirdRow (m d x : ℕ) :=
  1≤d ∧ d≤2*(Mean.degreeCut m)+m*(2*m+1) ∧
  2^(m*(2*m+1)-((2*(2*m+1)+5)*Walks.bitLength (2*m+1)+2*(2*m+1))) ≤ x

/-- Lemma 7A.1, including the order of choices. The same actual
absolutely irreducible and faithful prime-field representation satisfies
all three estimates. Only the middle estimate requires the large-rank
condition. Each real tolerance δ>0 contains 1/r for r sufficiently large. -/
theorem cohomology_bounds (r : ℕ) (hr : 1≤r) :
    ∃ C M : ℕ, ∀ m, ∀ _ : 2≤m, ∀ (D : KLWindows m)
      (K : ℕ→ℕ) (_ : NR_charge_formula m K) (_ : NR_spherical D K)
      (W : Mean.CharacterData m) (_ : Mean.RootStrings m W) (_ : Kostant.Formulas m W K)
      (L : ParabolicLaws m D) (_ : AlgebraicLaws m D L),
    ∃ d₁ d₂ d₃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀<p →
      ∃ V : Rep (ZMod p) (PSL m p), AbsolutelyAdmissible V ∧
        FirstRow m d₁ (finiteDimension V d₁) ∧
        (M≤m → SecondRow m r C d₂ (finiteDimension V d₂)) ∧
        ThirdRow m d₃ (finiteDimension V d₃) := by
  obtain ⟨C,M,middle⟩ := Walks.second_exponential_bound r hr
  refine ⟨C,M,?_⟩
  intro m hm D K charge sphere W S F L T
  let c := Weight.annularColumn m hm
  let obs := fun d : ℤ => normalizeCoeff (D.polynomial D.longest c)
    ((D.coxLength c:ℤ)-D.coxLength D.longest) d
  have hc := Weight.annular_coset m hm
  have greatest : ∀g, Bruhat (right c g) c := by
    simpa only [reverse_u,c] using L.rightMax (Weight.uWindow m hm) (increasing m hm)
  obtain ⟨x,hx,hx',ax⟩ := first_exponential_bound m hm D K charge sphere c hc greatest
  obtain ⟨z,hz,hz',az⟩ := Mean.third_exponential_bound m hm D K sphere W S F c hc greatest
  have mid : ∃ y : ℤ, 1≤y ∧ (M≤m → y≤(C*(m*m):ℕ) ∧ 2^(m*m-m*m/r)≤obs y) := by
    by_cases h : M≤m
    · obtain ⟨y,hy,cut,ay⟩ := middle m h D K charge sphere c hc greatest
      exact ⟨y,hy,fun _ => ⟨cut,ay⟩⟩
    · exact ⟨1,by decide,fun H => (h H).elim⟩
  obtain ⟨y,hy,ay⟩ := mid
  let b := max x.toNat (max y.toNat z.toNat)
  obtain ⟨p₀,large⟩ := all_degrees m hm D L T b
  refine ⟨x.toNat,y.toNat,z.toNat,p₀,?_⟩
  intro p inst hp
  obtain ⟨V,hV,e⟩ := large p hp
  have use (w : ℤ) (hw : 1≤w) (hb : w.toNat≤b) :
      finiteDimension V w.toNat = obs w := by
    have H := e w.toNat (by omega) hb
    simpa only [Int.toNat_of_nonneg (show 0≤w by omega),obs,c] using H
  have ex := use x hx (by dsimp [b];omega)
  have ey := use y hy (by dsimp [b];omega)
  have ez := use z hz (by dsimp [b];omega)
  refine ⟨V,hV,⟨by omega,by omega,?_⟩,?_,?_⟩
  · rw [ex]; exact ax
  · intro h
    obtain ⟨cut,lower⟩ := ay h
    exact ⟨by omega,by omega,ey.symm ▸ lower⟩
  · refine ⟨by omega,?_,ez.symm ▸ az⟩
    omega

end MuThree.Application
