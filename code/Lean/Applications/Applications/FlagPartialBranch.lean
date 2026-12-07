import Applications.FlagOpposite
import Applications.FlagOrbitRoute
import Applications.FlagGeomBranches

/-! The second 4F branch uses the actual open restriction and frame descent
of the same orbit atlas that gave the 4D coefficient. Taking opposites
implements the contravariant Dynkin equivalence. The two Hom lifts follow
from the odd boundary obstruction and frame-bundle equivalence. -/
noncomputable section
namespace MuThree.Application.FlagPartialBranch
open CategoryTheory Limits Opposite FlagRoute FlagIntegralGeometry FlagGeomBranches FlagRetained FlagNormalizedBranch
open FlagTransfer
variable {O K I : Type} [CommRing O] [Field K] [DecidableEq I] {D : ℕ} {full : Stage (PermutationRank.Perm D)}
  (T : Route I D full) [Preadditive T.dynkin.C] [Preadditive T.opened.stage.C] [Preadditive T.flags.stage.C]
  [Linear O T.flags.stage.C] [Linear K T.dynkin.K] [Linear K T.opened.stage.K] [Linear K T.flags.stage.K]
  [HasFiniteBiproducts T.dynkin.Kᵒᵖ] [T.restrict.generic.Linear K] [T.descend.generic.Linear K]

private instance opLinear {C E k : Type} [CommRing k] [Category.{0} C] [Preadditive C] [Linear k C]
    [Category.{0} E] [Preadditive E] [Linear k E] (F : C⥤E) [F.Linear k] : F.op.Linear k where
  map_smul {X Y} f r:=Quiver.Hom.unop_inj (F.map_smul r f.unop)

private def squareIso :
    (T.restrict.integral ⋙ T.descend.integral) ⋙ T.flags.stage.chars.generic ≅
      T.dynkin.chars.generic ⋙ (T.restrict.generic ⋙ T.descend.generic) :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ T.descend.square ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight T.restrict.square _ ≪≫ Functor.associator _ _ _

private def image {a : I} {x : PermutationRank.Perm D} (S : Survives T a x) :
    (T.restrict.integral ⋙ T.descend.integral).obj (T.dynkin.chars.parity a) ≅ T.flags.stage.chars.parity S.onFlags :=
  T.descend.integral.mapIso (T.restrict.keep _ _ S.restrict).some ≪≫ (T.descend.keep _ _ S.descend).some

private def ordinary {a : I} {x : PermutationRank.Perm D} (S : Survives T a x) (d : ℤ) :
    (T.restrict.generic ⋙ T.descend.generic).obj (T.dynkin.chars.IC a d) ≅ T.flags.stage.chars.IC S.onFlags d :=
  T.descend.generic.mapIso (T.restrict.keepIC _ _ S.restrict d).some ≪≫ (T.descend.keepIC _ _ S.descend d).some

variable {a b : I} {x w : PermutationRank.Perm D} (S : Survives T a x) (V : Survives T b w)
  (s : O→+*K) (diagonal : coeff (FlagOpposite.characters T.dynkin.chars) a a 0=1)
  (schur : ∀u : End ((FlagOpposite.characters T.dynkin.chars).IC a 0),∃c : K,u=c • 𝟙 _)

def square (scalars : ∀(Y : T.flags.stage.C) (r : O),
    T.flags.stage.chars.generic.map (r • 𝟙 Y)=s r • 𝟙 _) :
    Square s (source (FlagOpposite.characters T.dynkin.chars) a b diagonal schur)
      (pair (O:=O) T.flags.stage.chars S.onFlags V.onFlags).op where
  G:=T.flags.stage.Kᵒᵖ
  integral:=(T.restrict.integral ⋙ T.descend.integral).op
  change:=T.flags.stage.chars.generic.op
  generic:=(T.restrict.generic ⋙ T.descend.generic).op
  genericLinear:=opLinear (k:=K) _
  naturality:=(NatIso.op (squareIso T)).symm
  scalar Y r:=Quiver.Hom.unop_inj (scalars Y.unop r)
  low:=(image T S).op.symm
  high:=(image T V).op.symm

def oppositeHZero {O A : Type} [CommRing O] [Category.{0} A] [Preadditive A] [Linear O A]
    {Y : A} (H : HZero O Y) : HZero O (op Y) where
  evaluate:=
    { toFun:=fun f=>H.evaluate f.unop
      invFun:=fun c=>(H.evaluate.symm c).op
      left_inv:=fun f=>Quiver.Hom.unop_inj (H.evaluate.symm_apply_apply f.unop)
      right_inv:=fun _=>H.evaluate.apply_symm_apply _
      map_add':=fun f g=>H.evaluate.map_add _ _
      map_smul':=fun r f=>H.evaluate.map_smul r f.unop }
  id:=H.id

def branch (scalars : ∀(Y : T.flags.stage.C) (r : O),
    T.flags.stage.chars.generic.map (r • 𝟙 Y)=s r • 𝟙 _)
    (h0 : HZero O (T.flags.stage.chars.parity S.onFlags))
    (hk : HZero K (T.flags.stage.chars.generic.obj (T.flags.stage.chars.parity S.onFlags)))
    (color : I→ZMod 2) (openHom : Open T.restrict.integral T.dynkin.chars.parity color)
    (same : color a=color b) [T.descend.integral.Full] :
    Branch s (source (FlagOpposite.characters T.dynkin.chars) a b diagonal schur)
      (pair (O:=O) T.flags.stage.chars S.onFlags V.onFlags).op := by
  let F:=square T S V s diagonal schur scalars
  apply F.branch (oppositeHZero h0) (oppositeHZero hk)
  · change 𝟙 (op ((T.restrict.generic ⋙ T.descend.generic).obj (T.dynkin.chars.IC a (-0))))≠0
    intro zero
    let e:=ordinary T S (-0)
    have z:=congrArg (fun f : End _=>e.inv≫f.unop≫e.hom) zero
    exact FlagNormalizedBranch.regularIC _ _ _ (by simpa using z)
  · have h:=openHom.mixed a b same
    constructor
    · intro u
      obtain ⟨f,hf⟩:=T.descend.integral.map_surjective u.unop
      obtain ⟨v,hv⟩:=h.2 f
      exact ⟨v.op,Quiver.Hom.unop_inj (by change T.descend.integral.map (T.restrict.integral.map v)=u.unop;rw [hv,hf])⟩
    · intro u
      obtain ⟨f,hf⟩:=T.descend.integral.map_surjective u.unop
      obtain ⟨v,hv⟩:=h.1 f
      exact ⟨v.op,Quiver.Hom.unop_inj (by change T.descend.integral.map (T.restrict.integral.map v)=u.unop;rw [hv,hf])⟩

/-- The mixed boundary obstruction vanishes for the chosen pair by reading
the occurrence in the ordinary characteristic zero stalk, before lifting
both mixed maps. No independent equality of colours is assumed. -/
def fromOccurrence (scalars : ∀(Y : T.flags.stage.C) (r : O),
    T.flags.stage.chars.generic.map (r • 𝟙 Y)=s r • 𝟙 _)
    (h0 : HZero O (T.flags.stage.chars.parity S.onFlags))
    (hk : HZero K (T.flags.stage.chars.generic.obj (T.flags.stage.chars.parity S.onFlags)))
    {P : Type} [Category.{0} P] [Preadditive P] (color : I→ZMod 2) (stalk : I→T.dynkin.K⥤P)
    (live : 𝟙 ((stalk a).obj (T.dynkin.chars.IC a 0))≠0)
    (vanishing : ∀i j,color i≠color j → IsZero ((stalk i).obj (T.dynkin.chars.generic.obj (T.dynkin.chars.parity j))))
    (openHom : Open T.restrict.integral T.dynkin.chars.parity color) [T.descend.integral.Full]
    (occurs : coeff T.dynkin.chars b a 0=1) :
    Branch s (source (FlagOpposite.characters T.dynkin.chars) a b diagonal schur)
      (pair (O:=O) T.flags.stage.chars S.onFlags V.onFlags).op :=
  branch T S V s diagonal schur scalars h0 hk color openHom
    (same_parity T.dynkin.chars color stalk a b live vanishing (by omega))

end MuThree.Application.FlagPartialBranch
