import Applications.FlagRetained
import Applications.FlagIntegralPairing

/-! Construct the integral web side of 4F.1 over the complete DVR from
the original FullAt pairing and the modular summand selected in 4D.1.
The generic complement is checked using rank one on the whole web. -/
noncomputable section
namespace MuThree.Application.FlagRetained
open CategoryTheory Limits FlagTransfer FlagIntegralGeometry MuThree.MixedHom
open MuThree.BinaryGeometry.Pairing

variable {O K I C G : Type} [CommRing O] [Field K] [DecidableEq I]
  [Category.{0} C] [Preadditive C] [Linear O C] [Category.{0} G]
  [Preadditive G] [Linear K G] [HasFiniteBiproducts G]

/-- Categorical input of the chosen lifted Krull--Schmidt decomposition.
The lower matching and the selected summand carry their genuine normalized
generic characters; the only individual multiplicity needed is the already
proved 4D.1 coefficient. -/
theorem web {I₀ : IntegralPair} {i j n} (full : FullAt I₀ i j n)
    (A : Characters I C G) [A.generic.Additive] (x w : I) (R W Z : C)
    (integralPair : FlagIntegralPairing.Change O I₀ R W)
    (genericPair : FlagIntegralPairing.Change K I₀ (A.generic.obj R) (A.generic.obj W))
    (inc : A.parity w⟶W) (pr : W⟶A.parity w) (s : Z⟶W) (q : W⟶Z)
    (whole : pr≫inc+q≫s=𝟙 W) (leftId : inc≫pr=𝟙 _) (off : inc≫q=0) (rightId : s≫q=𝟙 _)
    (faithful : Function.Injective (A.generic.map : End R→_))
    (faithfulScalar : Function.Injective (fun a : O=>a • 𝟙 R))
    (nz : 𝟙 (A.generic.obj R)≠0) (schur : ∀a : End (A.generic.obj R),∃c : K,a=c • 𝟙 _)
    (lower : A.generic.obj R ≅ A.IC x 0) (one : coeff A w x 0=1) :
    Nonempty (Web n (⟨C,R,A.parity w⟩ : Objects O) K) := by
  obtain ⟨g,h,generate,back,pair⟩:=FlagIntegralPairing.normalized integralPair full
  obtain ⟨f,_,rank,_,_⟩:=FlagIntegralPairing.normalized genericPair full
  obtain ⟨enter,leave,retract⟩:=generic_retract A w x 0 (by omega)
  have inside : ∃i : A.generic.obj R⟶A.generic.obj (A.parity w),∃p,i≫p=𝟙 _ :=
    ⟨lower.hom≫enter,leave≫lower.inv,by simp [Category.assoc,←Category.assoc enter,retract]⟩
  have absent:=no_other nz f rank (A.generic.map inc) (A.generic.map pr) (A.generic.map s) (A.generic.map q)
    (by rw [←A.generic.map_comp,leftId,A.generic.map_id])
    (by rw [←A.generic.map_comp,off,A.generic.map_zero])
    (by rw [←A.generic.map_comp,rightId,A.generic.map_id]) inside
  exact ⟨⟨W,Z,inc,pr,s,q,whole,leftId,G,A.generic,faithful,schur,absent,g,h,generate,back,pair,faithfulScalar⟩⟩

end MuThree.Application.FlagRetained
