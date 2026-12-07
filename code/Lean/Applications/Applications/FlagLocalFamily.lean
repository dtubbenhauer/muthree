import Applications.FlagFixedMatrix
import Applications.FlagPrimePower
import Applications.FlagPunctured
import Applications.FlagPhysicalFullPair

/-! The actual ordinary middle forms of the aligned family. The physical
pair and the two permutations are selected just once. All primes dividing
the integer use the same pair; the reduced-word variable is introduced
only at the end. -/
noncomputable section
namespace MuThree.Application.FlagLocalFamily
open CategoryTheory Limits FlagOriginal FlagLocalTheorem SchubertLocal
open FlagPhysicalOrder FlagPhysicalFamily FlagDrawingInterpretation
open MuThree.BinaryGeometry.Pairing MuThree.MixedHom

variable {S : FlagWeightTheory.SchubertTheory} {L : Literature S} {F : Realization} (E : Charts F L)
  {n : ℕ} (hn : 2≤n)
abbrev chosen := ManuscriptFlags.chosen E n hn
abbrev physical := (selected E n hn).pair.hom.pair
local instance (t : Prime) : Fact t.val.Prime := ⟨t.property⟩

abbrev stage (t : Prime) := ((chosen E hn).full.coordinates t.val t.property).full
abbrev Q (t : Prime) := (chosen E hn).comparison t.val t.property

/-- Ordinary integral Bott--Samelson cochain models with all coefficient
extensions. The comparison on a bad fibre concerns the original physical
mixed lattices, the normalized projective action and the ordinary sheaf
operations. It has no field for a chosen cross coefficient, local ideal,
matrix, or cyclic summand. -/
structure Cochains where
  [add (t : Prime) : Preadditive (stage E hn t).C]
  [bip (t : Prime) : HasFiniteBiproducts (stage E hn t).C]
  integral : Integral (chosen E hn).D
  bott (t : Prime) : FlagReducedWords.Geometry (chosen E hn).D t.val (stage E hn t).C
  change (t : Prime) : CoefficientChange integral (FlagReducedWords.fibres (bott t))
  comparison (t : Prime) (bad : t.val∣n) :
    FlagFixedMatrix.Model (Q E hn t) (FlagReducedWords.fibres (bott t)) (physical E hn) (selected E n hn).arcs
attribute [instance] Cochains.add Cochains.bip

variable (H : Cochains E hn)

def Cochains.fibre (t : Prime) : Fibres (chosen E hn).D t.val (stage E hn t).C := by
  letI:=H.add t
  letI:=H.bip t
  exact FlagReducedWords.fibres (H.bott t)

def form (t : Prime) (bad : t.val∣n) :
    ParityMatrix (Cochains.fibre E hn H t) (chosen E hn).X.lower.w (chosen E hn).X.upper.w n :=
  by
  letI:=H.add t
  letI:=H.bip t
  exact FlagFixedMatrix.matrix _ _ _ (H.comparison t bad) (FlagPhysicalFullPair.selected E n hn) (by omega) bad (FlagOriginal.main L.RS (chosen E hn) hn).1

theorem all_words
    (q : Word (chosen E hn).D) (reduced : Reduced (chosen E hn).X.upper.w q) :
    let x:=(chosen E hn).X.lower.w
    ∃G : AddSubgroup (Coker (H.integral.naturalMap x q (middle x)).toIntLinearMap),
      Nonempty (Coker (H.integral.naturalMap x q (middle x)).toIntLinearMap ≃+ ZMod n × G) := by
  letI (t : Prime) : Preadditive (stage E hn t).C:=H.add t
  letI (t : Prime) : HasFiniteBiproducts (stage E hn t).C:=H.bip t
  exact FlagReducedWords.every_word (by omega : n≠0) H.integral (fun t=>(stage E hn t).C)
    H.bott H.change (chosen E hn).X.lower.w (chosen E hn).X.upper.w (form E hn H) q reduced

/-- The small sizes are included. The coordinates below act on the very
matrix computed for the ordinary local map of the prime-power web. -/
theorem prime_power (p k : ℕ) [hp : Fact p.Prime] (hk : 1≤k) (H : Cochains E (hp.out.two_le.trans (Nat.le_pow (by omega : 0<k)))) :
    let b : 2≤p^k:=hp.out.two_le.trans (Nat.le_pow (by omega))
    let t : Prime:=⟨p,hp.out⟩
    let P:=form E b H t (dvd_pow_self p (by omega))
    (chosen E b).D≤12*k*(p.log2+1) ∧
      MuThree.FlagLabels.LongestDecreasingBound (FlagLongest.word (chosen E b).X.lower.w) 3 ∧
      MuThree.FlagLabels.LongestDecreasingBound (FlagLongest.word (chosen E b).X.upper.w) 3 ∧
      ∃i j,∃Q : (Fin P.rows→ℤ_[p])≃ₗ[ℤ_[p]](Fin P.rows→ℤ_[p]),
        ∃T : (Fin P.cols→ℤ_[p])≃ₗ[ℤ_[p]](Fin P.cols→ℤ_[p]),
          ∀v t,Q (P.M.mulVec v) t=if t=i then (p:ℤ_[p])^k*(T v j) else 0 := by
  let b : 2≤p^k:=hp.out.two_le.trans (Nat.le_pow (by omega))
  let X:=chosen E b
  let t : Prime:=⟨p,hp.out⟩
  let P:=form E b H t (dvd_pow_self p (by omega))
  obtain ⟨low,lt,_,_,poly,_⟩:=FlagOriginal.main L.RS X b
  obtain ⟨_,two,three,budget⟩:=boundary_size X.boundary
  let A : Layered.Aligned S.H (p^k) :=
    ⟨X.D,X.X.upper.w,low ▸ lt,fun h=>X.size.trans (two h),fun h=>X.size.trans (three h),
    fun h=>X.size ▸ budget h,fun q hq=>by rw [←low,(X.full.coordinates q hq).evaluate]
                                          exact specialized _ (poly q hq)⟩
  have size:=FlagPrimePower.size S.H p k hp.out hk A
  obtain ⟨i,j,d,_,⟨u,assoc⟩,Q,T,eqn⟩:=FlagIntegralGeometry.unique_smith p P
  have avoids:=FlagOriginal.avoiding L.RS X.X
  refine ⟨size,avoids.1,avoids.2,i,j,Q.trans (FlagPrimePower.scaleRows u),T,?_⟩
  intro v t
  change (u:ℤ_[p])*(Q (P.M.mulVec v) t)=_
  rw [eqn]
  by_cases h:t=i
  · simp only [h,ite_true]
    rw [←mul_assoc,mul_comm (u:ℤ_[p]),assoc,Nat.cast_pow]
  · simp [h]

end MuThree.Application.FlagLocalFamily
