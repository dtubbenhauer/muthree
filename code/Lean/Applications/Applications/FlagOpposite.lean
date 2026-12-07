import Applications.FlagNormalizedBranch

/-! Opposite parity character categories for the contravariant Dynkin
comparison. A cohomological shift changes sign. In particular the
unshifted unit coefficient survives dualization unchanged. -/
noncomputable section
namespace MuThree.Application.FlagOpposite
open CategoryTheory Limits Opposite FlagTransfer FlagMultiplicity

variable {I C G : Type} [DecidableEq I] [Category.{0} C] [Category.{0} G] [Preadditive G]
  [HasFiniteBiproducts G] [HasFiniteBiproducts Gᵒᵖ]

def dualSum {N : ℕ} (f : Fin N→G) : op (⨁f) ≅ ⨁(fun j=>op (f j)) where
  hom:=biproduct.lift (fun j=>(biproduct.ι f j).op)
  inv:=biproduct.desc (fun j=>(biproduct.π f j).op)
  hom_inv_id:=by
    rw [biproduct.lift_desc]
    apply Quiver.Hom.unop_inj
    simp only [unop_sum,unop_comp,Quiver.Hom.unop_op,unop_id,biproduct.total]
  inv_hom_id:=by
    apply biproduct.hom_ext
    intro i
    apply biproduct.hom_ext'
    intro j
    by_cases eqn : j=i
    · subst i
      apply Quiver.Hom.unop_inj
      simp
    · simp only [Category.assoc,biproduct.lift_π,biproduct.ι_desc_assoc,Category.id_comp,
        biproduct.ι_π_ne _ eqn]
      exact Quiver.Hom.unop_inj (by simp [biproduct.ι_π_ne _ (Ne.symm eqn)])

def characters (A : Characters I C G) : Characters I Cᵒᵖ Gᵒᵖ where
  parity i:=op (A.parity i)
  generic:=A.generic.op
  IC i d:=op (A.IC i (-d))
  count E i d:=A.count E.unop i (-d)
  iso Y Z e:=by
    funext i d
    rw [A.iso _ _ e.unop.symm]
  zero _ h i t:=A.zero _ h.unop _ _
  sum N a i t:=by
    let f:=fun j=>(a j).unop
    let e : (⨁a).unop ≅ ⨁f := (dualSum f).unop
    rw [A.iso _ _ e,A.sum]
  basis j i k t:=by simp [A.basis]
  split b:=by
    obtain ⟨N,l,s,⟨e⟩⟩:=A.split b
    refine ⟨N,l,fun j=>-s j,?_⟩
    have z := e.op.symm ≪≫ dualSum (fun j=>A.IC (l j) (s j))
    exact ⟨by simpa using z⟩

theorem coeff_dual (A : Characters I C G) (w x : I) (d : ℤ) :
    coeff (characters A) w x d=coeff A w x (-d) := rfl

theorem unit_dual (A : Characters I C G) (w x : I) (h : ∀d,coeff A w x d=one d) :
    ∀d,coeff (characters A) w x d=one d := by
  intro d
  rw [coeff_dual,h]
  change (Finsupp.single 0 1 : Laurent) (-d)=(Finsupp.single 0 1 : Laurent) d
  by_cases eqn : d=0
  · subst d;rfl
  · rw [Finsupp.single_eq_of_ne (a':=-d) (by omega),Finsupp.single_eq_of_ne (a':=d) (by omega)]

end MuThree.Application.FlagOpposite
