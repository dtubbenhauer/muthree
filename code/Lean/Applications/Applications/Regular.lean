import Guralnick.RationalCohomology

/-! Regular inhomogeneous cochains on the affine group SL. A regular
vector-valued function is a finite sum of scalar polynomials in all matrix
entries times constant vectors. In positive degree the quotient below
uses the bar differential on both sides. The identification of regular
bar cohomology with rational group cohomology is Jantzen I.4.16. -/
noncomputable section
namespace MuThree.Application

variable {k : Type} [Field k] {n : ℕ}
abbrev SL (n : ℕ) (k : Type) [Field k] := Matrix.SpecialLinearGroup (Fin n) k

def regular (d : ℕ) (A : Rep k (SL n k)) :
    Submodule k ((Fin d → SL n k) → A) :=
  Submodule.span k {f | ∃ (P : MvPolynomial (Fin d × Fin n × Fin n) k) (a : A),
    f = fun x => MvPolynomial.eval (fun i => (x i.1).1 i.2.1 i.2.2) P • a}

def regularCycles (A : Rep k (SL n k)) (d : ℕ) :=
  regular d A ⊓ LinearMap.ker (inhomogeneousCochains.d A d).hom

def regularBoundaries (A : Rep k (SL n k)) (j : ℕ) :
    Submodule k (regularCycles A (j+1)) :=
  ((regular j A).map (inhomogeneousCochains.d A j).hom).comap
    (regularCycles A (j+1)).subtype

abbrev RationalPositive (A : Rep k (SL n k)) (j : ℕ) :=
  (regularCycles A (j+1)) ⧸ regularBoundaries A j

abbrev rationalDimension (A : Rep k (SL n k)) (j : ℕ) :=
  Module.finrank k (RationalPositive A j)

abbrev finiteDimension {G : Type} [Group G] (A : Rep k G) (d : ℕ) :=
  Module.finrank k (groupCohomology A d)

end MuThree.Application
