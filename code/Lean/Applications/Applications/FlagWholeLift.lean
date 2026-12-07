import Applications.FlagFixedLift

/-! An integral presentation of the *whole* signed web over the
complete coefficient ring. At a bad prime the same upper selected by
the two characteristic-zero flow terms supplies the web branch; an
individual modular index, a chosen integral retract, and the scalar
ideal involving that summand are all conclusions. -/
noncomputable section
namespace MuThree.Application.FlagWholeLift
open CategoryTheory Limits FlagTransfer FlagMultiplicity FlagGeomBranches FlagIntegralGeometry
open FlagIntegralAssembly FlagIntegralPairing FlagMissingMatching FlagSelectedLift
open MuThree.MixedHom MuThree.BinaryGeometry.Pairing

variable {O K I C G : Type} [CommRing O] [Field K] [CharZero K] [DecidableEq I]
  [Category.{0} C] [Preadditive C] [Linear O C] [HasFiniteBiproducts C] [IsIdempotentComplete C]
  [Category.{0} G] [Preadditive G] [Linear K G] [HasFiniteBiproducts G]
  (A : Characters I C G) [A.generic.Additive] (P : Decomposition I) (x w : I)

structure Decompositions (F : IntegralPair) (W : C) where
  integral : Change O F (A.parity x) W
  generic : Change K F (A.generic.obj (A.parity x)) (A.generic.obj W)
  ordinary : Split I (A.generic.obj W)
  matching : FlagMissingMatching.Labels ordinary (A.generic.obj (A.parity x)) x
  genericBasis (a) : ordinary.object a ≅ A.IC (ordinary.label a) (ordinary.shift a)
  lower : A.generic.obj (A.parity x) ≅ A.IC x 0
  E : Type
  [cat : Category.{0} E]
  [add : Preadditive E]
  residue : E
  modular : Split I residue
  lift : Integral A W P modular
  character (a b d) : P.coeff a b d=coeff A a b d
attribute [instance] Decompositions.cat Decompositions.add

theorem pairing {F : IntegralPair} {i j n} (full : FullAt F i j n) (pos : 0<n)
    (s : O→+*K) (inj : Function.Injective s)
    (scalars : ∀c : O,A.generic.map (c • 𝟙 (A.parity x))=s c • 𝟙 _)
    (h0 : HZero O (A.parity x)) (hk : HZero K (A.generic.obj (A.parity x)))
    (W : C) (M : Decompositions (O:=O) (K:=K) A P x F W)
    (diff : x≠w) (twoFlows : ∀a d,A.count (A.generic.obj W) a d=atom x a d+atom w a d)
    (unit : P.coeff w x=one) :
    Nonempty (Web n (FlagNormalizedBranch.pair (O:=O) A x w) K) := by
  obtain ⟨a,eqn,_⟩:=FlagFixedLift.selected A W P M.modular M.lift x w diff twoFlows M.lower M.character
  have found : P.coeff (M.modular.label a) x=one := eqn ▸ unit
  have h:=FlagIntegralAssembly.web full pos A W x s inj scalars h0 hk M.integral M.generic M.lower
    M.ordinary M.matching M.genericBasis M.modular P M.lift M.character a found
  rwa [eqn] at h

end MuThree.Application.FlagWholeLift
