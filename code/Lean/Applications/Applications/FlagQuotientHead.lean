import Applications.FlagProjectiveFull
import Applications.FlagRetained
import Mathlib.LinearAlgebra.Quotient.Basic

/-! The surviving simple head on the cyclotomic branch. The head
morphism factors through the actual quotient module, and its graded
kernel still contains every proper graded submodule. -/
noncomputable section
namespace MuThree.Application.FlagQuotientHead
open CategoryTheory Labels

variable {A : Type} [Ring A] {P S : ModuleCat A} (C : Cover P S) (J : Set A)

theorem contained (killed : Killed J S) : idealAction J P≤LinearMap.ker C.head := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,v,rfl⟩
  exact (C.head.map_smul a v).trans (killed a ha _)

def module := ModuleCat.of A (P ⧸ idealAction J P)

/-- Degree projections on the residue projective commute with its actual
graded quotient map. This holds whenever the homogeneous kernel contains
the projected relation, independent of the chosen simple head. -/
structure GradedMap (C : Cover P S) (J : Set A) where
  part : ℤ→module (P:=P) J → module (P:=P) J
  factor (d : ℤ) (x : P) : part d ((idealAction J P).mkQ x)=(idealAction J P).mkQ (C.part d x)

def quotient_cover (H : GradedMap C J) (killed : Killed J S) : Cover (module (P:=P) J) S where
  head := (idealAction J P).liftQ C.head (contained C J killed)
  onto:=by
    intro s
    obtain ⟨v,h⟩:=C.onto s
    exact ⟨(idealAction J P).mkQ v,h⟩
  simple:=C.simple
  part:=H.part
  maximal:=by
    intro N homogeneous proper
    let q: P→ₗ[A] (module (P:=P) J):=(idealAction J P).mkQ
    let N₀:=N.comap q
    have grad : Graded C.part N₀ := by
      intro z mem d
      change (idealAction J P).mkQ (C.part d z) ∈ N
      rw [←H.factor]
      exact homogeneous _ mem d
    have ntop : N₀≠⊤ := by
      intro top
      apply proper
      apply top_unique
      intro z _
      obtain ⟨u,rfl⟩:=(idealAction J P).mkQ_surjective z
      exact show u∈N₀ by rw [top]; trivial
    have inside:=C.maximal N₀ grad ntop
    intro z hz
    obtain ⟨u,rfl⟩:=(idealAction J P).mkQ_surjective z
    exact inside (show u∈N₀ from hz)

end MuThree.Application.FlagQuotientHead
