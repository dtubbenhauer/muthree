import Applications.FlagTransfer

/-! The two independently normalized projective lifts in the partial-flag
comparison of Lemma 4F.1 have the same shift. We first transport arbitrary
graded multiplicities with all source and target shifts retained. -/
noncomputable section
namespace MuThree.Application.FlagRelativeShift
open CategoryTheory Limits FlagTransfer FlagMultiplicity

variable {I J C K D L : Type} [DecidableEq I] [DecidableEq J] [Category.{0} C] [Category.{0} K]
    [Preadditive K] [HasFiniteBiproducts K] [Category.{0} D] [Category.{0} L]
    [Preadditive L] [HasFiniteBiproducts L]

structure Action (A : Characters I C K) (B : Characters J D L) where
  integral : C ⥤ D
  generic : K ⥤ L
  [additive : generic.Additive]
  square : integral ⋙ B.generic ≅ A.generic ⋙ generic
  intShift : ℤ → D ⥤ D
  genShift : ℤ → L ⥤ L
  changeShift (t) : intShift t ⋙ B.generic ≅ B.generic ⋙ genShift t
  shiftCount (t) (P : L) (i d) : B.count ((genShift t).obj P) i d=B.count P i (d-t)
  label : I → Option J
  injective (a b j) : label a=some j → label b=some j → a=b
  ordinaryDegree : I→ℤ
  integralDegree : I→ℤ
  modular (i j) (live : label i=some j) : integral.obj (A.parity i) ≅ (intShift (integralDegree i)).obj (B.parity j)
  rational (i j) (live : label i=some j) (d) : generic.obj (A.IC i d) ≅ B.IC j (d+ordinaryDegree i)
  killed (i) (dead : label i=none) (d) : IsZero (generic.obj (A.IC i d))
attribute [instance] Action.additive

theorem graded {A : Characters I C K} {B : Characters J D L} (F : Action A B)
    {a b : I} {x w : J} (lower : F.label a=some x) (upper : F.label b=some w) (t : ℤ) :
    coeff A b a t=coeff B w x (t+F.ordinaryDegree a-F.integralDegree b) := by
  obtain ⟨N,label,shift,⟨e⟩⟩:=A.split b
  let family:=fun i : Fin N=>A.IC (label i) (shift i)
  let k := t+F.ordinaryDegree a
  let iso := ((F.changeShift (F.integralDegree b)).app (B.parity w)).symm ≪≫
    (B.generic.mapIso (F.modular b w upper)).symm ≪≫ F.square.app (A.parity b) ≪≫
    F.generic.mapIso e ≪≫ F.generic.mapBiproduct family
  change A.count _ _ _=B.count _ _ (k-F.integralDegree b)
  rw [←F.shiftCount (F.integralDegree b) _ x k]
  change _=B.count ((B.generic ⋙ F.genShift (F.integralDegree b)).obj (B.parity w)) x k
  rw [B.iso _ _ iso,B.sum,A.iso _ _ e,A.sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [A.basis]
  change _=B.count (F.generic.obj (A.IC (label y) (shift y))) x k
  cases h : F.label (label y) with
  | none =>
    have ne : label y≠a := by rintro eq;rw [eq,lower] at h;contradiction
    rw [B.zero _ (F.killed _ h _)];simp [ne]
  | some z =>
    rw [B.iso _ _ (F.rational _ _ h _),B.basis]
    by_cases same : label y=a
    · have zz : z=x := Option.some.inj (h.symm.trans (same ▸ lower))
      simp [same,zz,k]
    · have zz : z≠x := fun eq=>same (F.injective _ _ _ (h.trans (congrArg some eq)) lower)
      simp [same,zz]

/-- The coefficient of the matching is the *constant* one, so the output
lift of the upper object has the same shift as the retained ordinary
lower simple. Applying the same argument to the matching's own diagonal
forces the two integral lifts to have a common shift. -/
theorem common {A : Characters I C K} {B : Characters J D L} (F : Action A B)
    {a b : I} {x w : J} (lower : F.label a=some x) (upper : F.label b=some w)
    (diagonal : coeff A a a 0=1) (chosen : coeff A b a 0=1)
    (matching : ∀d,coeff B x x d=one d) (selected : ∀d,coeff B w x d=one d) :
    F.integralDegree a=F.ordinaryDegree a ∧ F.integralDegree b=F.integralDegree a := by
  have h (z : ℤ) (eqn : one z=1) : z=0 := by
    by_contra nz
    change (Finsupp.single 0 1 : Laurent) z=1 at eqn
    rw [Finsupp.single_eq_of_ne (Ne.symm nz)] at eqn
    omega
  have A := graded F lower lower 0
  rw [diagonal,matching] at A
  have B := graded F lower upper 0
  rw [chosen,selected] at B
  have q:=h _ A.symm
  have r:=h _ B.symm
  omega

end MuThree.Application.FlagRelativeShift
