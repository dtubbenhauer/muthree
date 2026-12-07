import Applications.FlagIntegralGeometry
import Applications.FlagLocalOrdinary
import Applications.RankOneForm

/-! The middle map of the ordinary, non-equivariant local intersection form
of a parity extension. The integral web pairing is passed through the actual
cyclotomic, orbit, bundle and cell functors before its invariant factor is
calculated. No condition about the entries, rank or elementary divisors of
the middle matrix is imposed on the input. -/
noncomputable section
namespace MuThree.Application.FlagIntegralGeometry
open CategoryTheory Limits FlagAdjunction FlagLocalGeneric LocalForm SchubertLocal

variable (p : ℕ) [Fact p.Prime]
abbrev O := ℤ_[p]
abbrev K := ℚ_[p]

structure Diagram (n : ℕ) where
  web : Objects (O p)
  both : Objects (O p)
  left : Objects (O p)
  right : Objects (O p)
  fixed : Objects (O p)
  opened : Objects (O p)
  dynkin : Source (K p)
  pairing : Web n web (K p)
  quotient : Branch (algebraMap (O p) (K p)) dynkin web
  frames : Branch (algebraMap (O p) (K p)) dynkin both.op
  leftFlag : Refinement both left
  rightFlag : Refinement left right
  fixFlag : Restrict right fixed
  openUnion : Restrict fixed opened

theorem Diagram.closed_ideal {n : ℕ} (D : Diagram p n) : D.opened.ideal=Ideal.span {(n:O p)} :=
  (restrict_preserves D.openUnion).trans ((restrict_preserves D.fixFlag).trans
    ((refine_preserves D.rightFlag).trans ((refine_preserves D.leftFlag).trans
    ((partial_flags _ (IsFractionRing.injective (O p) (K p)) D.dynkin _ _ D.quotient D.frames).symm.trans (web_ideal D.pairing)))))

variable {n d : ℕ} {C A G E : Type} [Category.{0} C] [Category.{0} A] [Category.{0} G] [Category.{0} E]
    [Preadditive G] [HasFiniteBiproducts G] [Preadditive E] [HasFiniteBiproducts E] [Linear (K p) E]
    {B : Fibres d p C} {x w : Equiv.Perm (Fin d)}

/-- An adapted choice of finite free stalk and costalk bases for the actual
middle natural transformation. This records coordinates without any assertion
about its invariant factors. -/
structure Middle (B : Fibres d p C) (x w : Equiv.Perm (Fin d)) where
  rows : ℕ
  cols : ℕ
  M : Matrix (Fin rows) (Fin cols) (O p)
  source : (Fin cols→O p) ≃ₗ[O p] (B.costalk x (middle x)).obj (B.parity w)
  target : (Fin rows→O p) ≃ₗ[O p] (B.stalk x (middle x)).obj (B.parity w)
  actual (u) : target (M.mulVec u)=((B.naturalMap x (middle x)).app (B.parity w)).hom (source u)

theorem positive_of_ideal {i j : ℕ} (M : Matrix (Fin i) (Fin j) (O p)) (hn : n≠0)
    (ideal : entryIdeal M=Ideal.span {(n:O p)}) : 0<(M.map (algebraMap (O p) (K p))).rank := by
  apply FlagCell.positive_rank
  intro zero
  have each (a b) : M a b=0 := (IsFractionRing.injective (O p) (K p)) (by
    simpa using congrArg (fun N : Matrix (Fin i) (Fin j) (K p)=>N a b) zero)
  have bot : entryIdeal M=⊥ := by
    apply le_antisymm _ bot_le
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨a,b⟩,rfl⟩
    simpa using each a b
  have eqn : (n:O p)=0 := Ideal.span_singleton_eq_bot.mp (ideal.symm.trans bot)
  exact hn (Nat.cast_eq_zero.mp eqn)

/-- A middle map has exactly one nonzero direction with entry ideal generated
by the original integer. The rational multiplicity is read on the *same*
upper parity object on the full flag, and the lower cell is x. -/
def parity_matrix (D : Diagram p n) (hn : n≠0) (bas : Middle p B x w)
    {T : Type} [Category.{0} T] [Preadditive T] [Linear (O p) T]
    (S : ℤ→T) (cell : Cell S D.opened.lower D.opened.upper bas.M)
    (chars : FlagTransfer.Characters (Equiv.Perm (Fin d)) A G)
    (F : D.opened.C ⥤ E)
    (baseScalar : ∀a : O p,F.map (a • 𝟙 D.opened.lower)=((algebraMap (O p) (K p)) a) • 𝟙 _)
    (U : OpenIC (k:=K p) chars x (F.obj D.opened.lower))
    (natural : F.obj D.opened.upper ≅ U.restrict.obj (chars.generic.obj (chars.parity w)))
    (occurs : FlagTransfer.coeff chars w x 0=1) : ParityMatrix B x w n := by
  have closed := (cell_ideal bas.M cell).symm.trans (D.closed_ideal p)
  have upper := rank_le bas.M cell (algebraMap (O p) (K p)) F baseScalar
    (generic_at_cell chars x w _ _ U natural occurs)
  have lower := positive_of_ideal p bas.M hn closed
  exact ⟨bas.rows,bas.cols,bas.M,bas.source,bas.target,bas.actual,Nat.le_antisymm upper (Nat.succ_le_of_lt lower),(composite_ideal _).trans closed⟩

/-- The row and column operations are unimodular over the complete DVR. -/
theorem unique_smith {B : Fibres d p C} (P : ParityMatrix B x w n) :
    ∃i j a, a≠0 ∧ Associated a (n:O p) ∧
      ∃L : (Fin P.rows→O p) ≃ₗ[O p] (Fin P.rows→O p),
      ∃R : (Fin P.cols→O p) ≃ₗ[O p] (Fin P.cols→O p),
        ∀u k,L (P.M.mulVec u) k=if k=i then a*(R u j) else 0 :=
  padic_smith p P.M (n:O p) P.rankOne P.scalarIdeal

end MuThree.Application.FlagIntegralGeometry
