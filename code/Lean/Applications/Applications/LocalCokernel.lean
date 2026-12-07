import Applications.RankOneForm
import Applications.PrimarySummands
import Applications.PadicTorsion
import Mathlib.NumberTheory.Padics.RingHoms

noncomputable section
namespace MuThree.Application.LocalForm
open Primary

variable {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

abbrev Cokernel (M : Matrix ι κ R) := (ι→R) ⧸ LinearMap.range M.mulVecLin

/-- A diagonalized local form yields the indicated direct summand
in the actual cokernel. Both maps descend from the specified integral
bases. -/
def diagonal_cokernel (M : Matrix ι κ R) (i : ι) (j : κ) (d : R)
    (Q : (ι→R)≃ₗ[R](ι→R)) (P : (κ→R)≃ₗ[R](κ→R))
    (diag : ∀x k,Q (M.mulVec x) k=if k=i then d*(P x j) else 0) :
    Summand (R ⧸ Ideal.span {d}) (Cokernel M) := by
  let I : Ideal R := Ideal.span {d}
  let A := LinearMap.range M.mulVecLin
  let inc : R→ₗ[R](ι→R) := Q.symm.toLinearMap.comp (LinearMap.single R (fun _ : ι=>R) i)
  let pr : (ι→R)→ₗ[R]R := (LinearMap.proj i).comp Q.toLinearMap
  have hp : A≤Submodule.comap pr I := by
    rintro _ ⟨v,rfl⟩
    change Q (M.mulVec v) i ∈ Ideal.span {d}
    rw [diag,if_pos rfl];exact Ideal.mem_span_singleton.mpr ⟨_,rfl⟩
  have hi : I≤Submodule.comap inc A := by
    intro t ht
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ht
    refine ⟨P.symm (Pi.single j b),?_⟩
    apply Q.injective
    funext k
    change Q (M.mulVec _) k=Q (Q.symm (Pi.single i (d*b))) k
    rw [diag,Q.apply_symm_apply,P.apply_symm_apply]
    by_cases h : k=i <;> simp [h,Pi.single_apply]
  let fm := I.mapQ A inc hi
  let gm := A.mapQ I pr hp
  refine ⟨fm.toAddMonoidHom,gm.toAddMonoidHom,?_⟩
  intro t
  obtain ⟨a,rfl⟩ := I.mkQ_surjective t
  change Submodule.Quotient.mk (pr (inc a)) = _
  change Submodule.Quotient.mk (Q (Q.symm (Pi.single i a)) i) = _
  simp

theorem padic_cokernel (p e : ℕ) [Fact p.Prime] (M : Matrix ι κ ℤ_[p])
    (one : (M.map (algebraMap ℤ_[p] ℚ_[p])).rank=1)
    (image : scalarIdeal M=Ideal.span {(p:ℤ_[p])^e}) :
    Nonempty (Summand (ZMod (p^e)) (Cokernel M)) := by
  obtain ⟨i,j,d,_,assoc,Q,P,diag⟩ := padic_smith p M _ one image
  let I := Ideal.span {d}
  let f : ℤ_[p]→+*ZMod (p^e) := PadicInt.toZModPow e
  have ker : I=RingHom.ker f := (Ideal.span_singleton_eq_span_singleton.mpr assoc).trans (PadicInt.ker_toZModPow e).symm
  let E := ((Ideal.quotEquivOfEq ker).trans (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective f))).toAddEquiv
  let s := diagonal_cokernel M i j d Q P diag
  exact ⟨⟨s.includeMap.comp E.symm.toAddMonoidHom,E.toAddMonoidHom.comp s.projectMap,by intro x; exact (congrArg E (s.retract (E.symm x))).trans (E.apply_symm_apply x)⟩⟩


/-- A split cyclic summand in the p-adic scalar extension descends:
lift a torsion generator and restrict the retraction to integral classes. -/
noncomputable def descend_primary {G : Type} [AddCommGroup G] (p e : ℕ) [Fact p.Prime]
    (s : Summand (ZMod (p^e)) (TensorProduct ℤ ℤ_[p] G)) :
    Summand (ZMod (p^e)) G := by
  let q := p^e
  let ext : G→+(TensorProduct ℤ ℤ_[p] G) := (TensorProduct.mk ℤ ℤ_[p] G 1).toAddMonoidHom
  have killed : q • s.includeMap 1=0 := by
    rw [←map_nsmul,nsmul_eq_mul]
    simp [q]
  have lifts := Primary.lift_torsion p e (s.includeMap 1) killed
  let g := lifts.choose
  have ann := lifts.choose_spec.1
  have lifted := lifts.choose_spec.2
  let f : {f : ℤ→+G // f q=0} := ⟨zmultiplesHom G g,by change (q:ℤ) • g=0; rw [natCast_zsmul]; exact ann⟩
  refine ⟨ZMod.lift q f,s.projectMap.comp ext,?_⟩
  intro x
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
  change s.projectMap (ext (ZMod.lift q f (z : ZMod q)))=_
  rw [ZMod.lift_coe]
  change s.projectMap (ext (z • g))=(z : ZMod q)
  rw [map_zsmul,map_zsmul,show ext g=s.includeMap 1 from lifted,s.retract,zsmul_eq_mul,mul_one]

end MuThree.Application.LocalForm
