import Applications.FlagIntegralAssembly
import Applications.FlagGenericWeb

/-! For the two-flow web the summand selected in the arbitrary-web proof
is exactly the fixed upper label at every bad prime. This identifies the
upper in the local-form argument independently of any reduced expression. -/
noncomputable section
namespace MuThree.Application.FlagFixedLift
open CategoryTheory Limits FlagMultiplicity FlagTransfer FlagSelectedLift FlagMissingMatching
open scoped BigOperators

variable {I C G E : Type} [DecidableEq I] [Category.{0} C] [Preadditive C] [HasFiniteBiproducts C]
  [Category.{0} G] [Preadditive G] [HasFiniteBiproducts G]
  [Category.{0} E] [Preadditive E]

/-- A summand has positive generic character at its *own* label and its
actual integral shift. In the characteristic-zero two-flow decomposition,
that determines both the label and shift. -/
theorem upper (A : Characters I C G) [A.generic.Additive] (W : C) (P : Decomposition I)
    {V : E} (M : Split I V) (L : Integral A W P M) (x w : I)
    (twoFlows : ∀i d,A.count (A.generic.obj W) i d=atom x i d+atom w i d)
    (a : Fin M.N) (different : M.label a≠x) :
    M.label a=w ∧ M.shift a=0 := by
  let family:=fun j : Fin M.N=>(L.shift (M.shift j)).obj (A.parity (M.label j))
  let iso:=A.generic.mapIso L.lifts ≪≫ A.generic.mapBiproduct family
  have total:=twoFlows (M.label a) (M.shift a)
  rw [A.iso _ _ iso,A.sum] at total
  have own : A.count ((A.generic.obj ∘ family) a) (M.label a) (M.shift a)=1 := by
    change A.count (A.generic.obj ((L.shift (M.shift a)).obj (A.parity (M.label a)))) _ _=_
    rw [L.character,sub_self,P.diagonal]
  have le:=Finset.single_le_sum (f:=fun j=>A.count ((A.generic.obj ∘ family) j) (M.label a) (M.shift a))
    (fun _ _=>Nat.zero_le _) (Finset.mem_univ a)
  change A.count ((A.generic.obj ∘ family) a) (M.label a) (M.shift a)≤
    ∑j,A.count ((A.generic.obj ∘ family) j) (M.label a) (M.shift a) at le
  rw [own,total] at le
  rw [atom,if_neg (fun h=>different h.1.symm),zero_add] at le
  by_contra bad
  have ne : ¬(w=M.label a ∧ M.shift a=0) := fun h=>bad ⟨h.1.symm,h.2⟩
  rw [atom,if_neg ne] at le
  omega

/-- Both ordinary atoms are present in the whole web. Since the matching
has no ordinary term at the upper label, the latter must come from an
actual nonmatching modular summand, even for an arbitrary displayed
Krull--Schmidt decomposition of the reduction. -/
theorem selected (A : Characters I C G) [A.generic.Additive] (W : C) (P : Decomposition I)
    {V : E} (M : Split I V) (L : Integral A W P M) (x w : I) (diff : x≠w)
    (twoFlows : ∀i d,A.count (A.generic.obj W) i d=atom x i d+atom w i d)
    (matching : A.generic.obj (A.parity x) ≅ A.IC x 0)
    (coefficient : ∀a b d,P.coeff a b d=coeff A a b d) :
    ∃a : Fin M.N,M.label a=w ∧ M.shift a=0 := by
  let family:=fun j : Fin M.N=>(L.shift (M.shift j)).obj (A.parity (M.label j))
  let iso:=A.generic.mapIso L.lifts ≪≫ A.generic.mapBiproduct family
  have total:=twoFlows w 0
  rw [A.iso _ _ iso,A.sum] at total
  have notzero : (∑j,A.count ((A.generic.obj ∘ family) j) w 0)≠0 := by
    rw [total];simp [atom,diff]
  obtain ⟨a,_,nz⟩:=Finset.exists_ne_zero_of_sum_ne_zero notzero
  apply Exists.intro a
  apply upper A W P M L x w twoFlows a
  intro same
  apply nz
  change A.count (A.generic.obj ((L.shift (M.shift a)).obj (A.parity (M.label a)))) w 0=0
  rw [L.character,same,coefficient]
  unfold coeff
  rw [A.iso _ _ matching,A.basis]
  exact if_neg (fun h=>diff h.1)

end MuThree.Application.FlagFixedLift
