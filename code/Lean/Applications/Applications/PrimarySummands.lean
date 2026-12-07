import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Abel

/-! Integral assembly in Corollary 4F.2. Embeddings and retractions
for the separate primary cyclic summands need not be preselected to
commute. All off-diagonal composites vanish by coprimality. -/
noncomputable section
namespace MuThree.Application.Primary
open scoped BigOperators

variable {G A : Type} [AddCommGroup G] [AddCommGroup A]

structure Summand (A G : Type) [AddCommGroup A] [AddCommGroup G] where
  includeMap : A→+G
  projectMap : G→+A
  retract : ∀x, projectMap (includeMap x)=x

def Summand.decompose (s : Summand A G) : G≃+A×s.projectMap.ker where
  toFun g := (s.projectMap g,⟨g-s.includeMap (s.projectMap g),by simp [s.retract]⟩)
  invFun x := s.includeMap x.1+x.2
  left_inv x := by simp
  right_inv x := by rcases x with ⟨a,⟨g,h⟩⟩;change s.projectMap g=0 at h;ext <;> simp [h,s.retract]
  map_add' x y := by ext <;> simp;abel

private theorem away {a b : ℕ} (cop : a.Coprime b) (f : ZMod a→+ZMod b) (x : ZMod a) : f x=0 := by
  have zero : (a:ZMod b)*f x=0 := by
    rw [←nsmul_eq_mul,←map_nsmul,nsmul_eq_mul];simp
  exact (ZMod.isUnit_iff_coprime a b).mpr cop |>.mul_right_eq_zero.mp zero

def assemble {ι : Type} [Fintype ι] (a : ι→ℕ) (cop : Pairwise (fun i j=>Nat.Coprime (a i) (a j)))
    (s : ∀i,Summand (ZMod (a i)) G) : Summand (ZMod (∏i,a i)) G := by
  classical
  let crt := (ZMod.prodEquivPi a cop).toAddEquiv
  let ins : ((i:ι)→ZMod (a i))→+G :=
    { toFun := fun x=>∑i,(s i).includeMap (x i)
      map_zero' := by simp
      map_add' := by intro x y;simp [Finset.sum_add_distrib] }
  let proj : G→+((i:ι)→ZMod (a i)) := { toFun := fun x i=>(s i).projectMap x, map_zero' := by ext;simp, map_add' := by intro x y;ext;simp }
  refine ⟨ins.comp crt.toAddMonoidHom,crt.symm.toAddMonoidHom.comp proj,?_⟩
  intro x
  apply crt.injective
  change crt (crt.symm (proj (ins (crt x))))=crt x
  rw [AddEquiv.apply_symm_apply]
  funext i
  change (s i).projectMap (∑j,(s j).includeMap (crt x j))=crt x i
  rw [map_sum,Finset.sum_eq_single i]
  · exact (s i).retract _
  · intro j _ ne
    exact away (cop ne) ((s i).projectMap.comp (s j).includeMap) _
  · simp

/-- Prime-by-prime cyclic summands in an integral group yield one
direct cyclic factor of order n, even when their exponents differ. -/
def cyclic_factor (n : ℕ) (nonzero : n≠0)
    (primary : ∀p∈n.primeFactors, Summand (ZMod (p^n.factorization p)) G) : Summand (ZMod n) G := by
  classical
  let a : (p : n.primeFactors)→ℕ := fun p=>p.val^n.factorization p.val
  have prod : ∏p,a p=n := by
    dsimp [a]
    rw [Finset.prod_attach n.primeFactors (fun p => p ^ n.factorization p)]
    exact Nat.factorization_prod_pow_eq_self nonzero
  have cop : Pairwise (fun i j=>Nat.Coprime (a i) (a j)) := by
    intro i j diff
    have pi := Nat.prime_of_mem_primeFactors i.property
    have pj := Nat.prime_of_mem_primeFactors j.property
    exact ((Nat.coprime_primes pi pj).mpr (fun h=>diff (Subtype.ext h))).pow _ _
  exact prod ▸ assemble a cop (fun i=>primary i.val i.property)

theorem direct_factor (n : ℕ) (nonzero : n≠0)
    (primary : ∀p∈n.primeFactors, Summand (ZMod (p^n.factorization p)) G) :
    ∃H : AddSubgroup G, Nonempty (G≃+ZMod n × H) :=
  ⟨_,⟨(cyclic_factor n nonzero primary).decompose⟩⟩

end MuThree.Application.Primary
