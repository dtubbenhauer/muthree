import Applications.SchubertLocal
import Mathlib.Algebra.Module.Torsion
import Mathlib.LinearAlgebra.Isomorphisms

/-! The punctured-neighborhood cohomology in Remark 4F.3. Evenness of
the costalk one degree later makes the cohomology of the puncture the
cokernel; the whole torsion submodule is recovered from its one Smith
entry. -/
noncomputable section
namespace MuThree.Application.FlagPunctured
open LocalForm SchubertLocal CategoryTheory
open scoped nonZeroDivisors

variable {R U ι κ : Type} [CommRing R] [IsDomain R] [AddCommGroup U] [Module R U]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- In the cokernel of a rank-one diagonal form, a torsion representative
must have all its off-pivot coordinates zero. -/
theorem diagonal_torsion (M : Matrix ι κ R) (i : ι) (j : κ) (d : R) (nz : d≠0)
    (Q : (ι→R)≃ₗ[R](ι→R)) (P : (κ→R)≃ₗ[R](κ→R))
    (diag : ∀x k,Q (M.mulVec x) k=if k=i then d*(P x j) else 0)
    (f : (ι→R) →ₗ[R] U) (surj : Function.Surjective f)
    (exactness : LinearMap.ker f=LinearMap.range M.mulVecLin) :
    Nonempty ((R ⧸ Ideal.span {d}) ≃ₗ[R] Submodule.torsion R U) := by
  classical
  let g : R →ₗ[R] U := (f.comp Q.symm.toLinearMap).comp (LinearMap.single R (fun _ : ι=>R) i)
  have mem (v : ι→R) : f v=0 ↔ ∃c : R,Q v=Pi.single i (d*c) := by
    change v∈LinearMap.ker f ↔ _
    rw [exactness]
    constructor
    · rintro ⟨q,rfl⟩
      refine ⟨P q j,funext (fun k=>?_)⟩
      change Q (M.mulVec q) k=_
      rw [diag];by_cases hk : k=i <;> simp [hk,Pi.single_apply]
    · rintro ⟨c,eqn⟩
      refine ⟨P.symm (Pi.single j c),Q.injective ?_⟩
      rw [eqn]
      funext k
      change Q (M.mulVec _) k=_
      rw [diag,P.apply_symm_apply]
      by_cases hk : k=i <;> simp [hk,Pi.single_apply]
  have kernel : LinearMap.ker g=Ideal.span {d} := by
    ext a
    change f (Q.symm (Pi.single i a))=0 ↔ a∈Ideal.span {d}
    rw [mem,Q.apply_symm_apply,Ideal.mem_span_singleton]
    constructor
    · rintro ⟨c,h⟩
      exact ⟨c,by simpa using congrFun h i⟩
    · rintro ⟨c,rfl⟩
      exact ⟨c,rfl⟩
  have image : LinearMap.range g=Submodule.torsion R U := by
    ext z
    rw [Submodule.mem_torsion_iff]
    constructor
    · rintro ⟨q,rfl⟩
      refine ⟨⟨d,mem_nonZeroDivisors_iff_ne_zero.mpr nz⟩,?_⟩
      change d • g q=0
      rw [←map_smul]
      change d*q∈LinearMap.ker g
      rw [kernel,Ideal.mem_span_singleton]
      exact dvd_mul_right d q
    · rintro ⟨r,zero⟩
      obtain ⟨v,rfl⟩:=surj z
      have kzero : f ((r:R) • v)=0 := (f.map_smul ..).trans zero
      obtain ⟨c,eqn⟩:=(mem _).mp kzero
      rw [map_smul] at eqn
      have supported : Q v=Pi.single i (Q v i) := by
        funext k
        by_cases h:k=i
        · subst k;simp
        · have e:=congrFun eqn k
          have z : (r:R)*Q v k=0 := by simpa [Pi.single_apply,h] using e
          have y := (mul_eq_zero.mp z).resolve_left (mem_nonZeroDivisors_iff_ne_zero.mp r.property)
          simp [Pi.single_apply,h,y]
      refine ⟨Q v i,?_⟩
      change f (Q.symm (Pi.single i (Q v i)))=f v
      rw [←supported,Q.symm_apply_apply]
  exact ⟨((Submodule.quotEquivOfEq _ _ kernel.symm).trans g.quotKerEquivRange).trans (LinearEquiv.ofEq _ _ image)⟩

/-- The two exact maps are the consecutive arrows of the localization
triangle in cohomology. The vanishing of the next costalk is the parity
condition. The input middle form is the parity extension of the same
upper permutation and the same closed lower cell, in degree −length(x). -/
theorem puncture {D p n : ℕ} [Fact p.Prime] {C : Type} [Category.{0} C]
    {B : Fibres D p C} {x w : Equiv.Perm (Fin D)} (A : ParityMatrix B x w n)
    {P N : Type} [AddCommGroup P] [Module ℤ_[p] P] [AddCommGroup N]
    [Module ℤ_[p] N] [Subsingleton N]
    (stalkToOpen : (B.stalk x (middle x)).obj (B.parity w) →ₗ[ℤ_[p]] P)
    (nextCostalk : P →ₗ[ℤ_[p]] N)
    (atStalk : Function.Exact (((B.naturalMap x (middle x)).app (B.parity w)).hom) stalkToOpen)
    (atOpen : Function.Exact stalkToOpen nextCostalk) :
    Nonempty ((ℤ_[p] ⧸ Ideal.span {(n:ℤ_[p])}) ≃ₗ[ℤ_[p]] Submodule.torsion ℤ_[p] P) := by
  let f := stalkToOpen.comp A.target.toLinearMap
  have surj : Function.Surjective f := by
    intro u
    obtain ⟨y,rfl⟩ := (atOpen u).mp (Subsingleton.elim _ _)
    exact ⟨A.target.symm y,by simp [f]⟩
  have kernel : LinearMap.ker f=LinearMap.range A.M.mulVecLin := by
    ext y
    change stalkToOpen (A.target y)=0 ↔ _
    rw [atStalk]
    constructor
    · rintro ⟨b,h⟩
      refine ⟨A.source.symm b,A.target.injective ?_⟩
      change A.target (A.M.mulVec _)=_
      rw [A.actual,A.source.apply_symm_apply,h]
    · rintro ⟨b,rfl⟩
      exact ⟨A.source b,(A.actual b).symm⟩
  obtain ⟨i,j,d,nz,assoc,Q,T,diag⟩:=padic_smith p A.M _ A.rankOne A.scalarIdeal
  obtain ⟨eq⟩:=diagonal_torsion A.M i j d nz Q T diag f surj kernel
  exact ⟨(Submodule.quotEquivOfEq _ _ (Ideal.span_singleton_eq_span_singleton.mpr assoc).symm).trans eq⟩

end MuThree.Application.FlagPunctured
