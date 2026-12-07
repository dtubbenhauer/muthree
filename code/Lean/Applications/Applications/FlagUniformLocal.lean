import Applications.FlagLocalFamily

/-! Local cochain, sheaf and projective realizations before an integer,
pair of canonical-flow labels, or prime divisor is chosen. The geometric
catalogue ranges over signed rectangular weights. The foam catalogue
ranges over all interpreted integral drawings, including every possible
marked upper drawing, and all primes. Specialization constructs the
pair-specific Cochains used in the local matrix proof. -/
noncomputable section
namespace MuThree.Application.FlagUniformLocal
set_option maxHeartbeats 1800000
open FlagTableSize
open CategoryTheory Limits FlagOriginal FlagRoute SchubertLocal FlagMatchingScalars
open FlagPhysicalOrder FlagPhysicalCut FlagPhysicalFamily FlagWeightTheory FlagDrawingInterpretation
open MuThree.BinaryGeometry.Pairing MuThree.FlagLabels
variable {S : SchubertTheory} (L : Literature S)
noncomputable local instance labelDec {r : ℕ} {ν : List ℕ} : DecidableEq (Label r ν):=Classical.decEq _
local instance (t : Prime) : Fact t.val.Prime:=⟨t.property⟩

abbrev weightStage (bs : List Bool) (t : Prime) := (At L bs t.val).atlas.full.stage

/-- Ordinary cochains depend only on flag dimension, weight presentation
and coefficient prime. Both normalized sheaves and the Bott--Samelson
resolution belong to the same full flag category. -/
structure Sheaves where
  integral (D : ℕ) : Integral D
  [add (bs : List Bool) (t : Prime) : Preadditive (weightStage L bs t).C]
  [bip (bs : List Bool) (t : Prime) : HasFiniteBiproducts (weightStage L bs t).C]
  bott (bs : List Bool) (t : Prime) : FlagReducedWords.Geometry (flagSize bs.length (weights bs)) t.val (weightStage L bs t).C
  change (bs : List Bool) (t : Prime) : CoefficientChange (integral _) (FlagReducedWords.fibres (bott bs t))
attribute [instance] Sheaves.add Sheaves.bip

variable {L}
abbrev atDrawing {bs : List Bool} {n : ℕ} (P : Pair n) {k : ℕ} {Ports : Type} (arcs : Arcs k Ports)
    (C : Crystal bs) {disk : DualDrawing} (Y : Drawing P.hom P.through C arcs L disk) (nz : n≠0) (t : Prime) :=
  let G:=(rational Y).model
  atPrime G L.native L.RS (realization G nz (At L bs t.val) (field Y t.val t.property))

/-- General p-adic realization of an arbitrary interpreted integral
foam object with the indicated matching. No binary choice, aligned cut,
divisor, local invariant or reduced word indexes these primitives. -/
structure LiteratureModels (L : Literature S) extends Sheaves L where
  drawing {bs : List Bool} {n : ℕ} (P : Pair n) {k : ℕ} {Ports : Type} (arcs : Arcs k Ports)
    (C : Crystal bs) {disk : DualDrawing} (Y : Drawing P.hom P.through C arcs L disk) (nz : n≠0) (t : Prime) :
    letI:=add bs t
    letI:=bip bs t
    let B : Fibres (flagSize bs.length (weights bs)) t.val (weightStage L bs t).C:=FlagReducedWords.fibres (bott bs t)
    FlagFixedMatrix.Model (atDrawing P arcs C Y nz t) B P.hom.pair arcs

variable {F : Realization} (E : Charts F L) (M : LiteratureModels L)
def specialize (n : ℕ) (hn : 2≤n) : FlagLocalFamily.Cochains E hn := by
  let w:=selected E n hn
  let bs:=normalize w.bs
  exact {
    add:=fun t=>M.toSheaves.add bs t
    bip:=fun t=>M.toSheaves.bip bs t
    integral:=M.integral _
    bott:=fun t=>M.bott bs t
    change:=fun t=>M.change bs t
    comparison:=fun t _=>M.drawing w.pair w.arcs (E.crystal bs) w.chart (by omega) t }

def form (n : ℕ) (hn : 2≤n) (t : Prime) (bad : t.val∣n) :=
  FlagLocalFamily.form E hn (specialize E M n hn) t bad

theorem all_words (n : ℕ) (hn : 2≤n) (q : Word (ManuscriptFlags.chosen E n hn).D)
    (reduced : Reduced (ManuscriptFlags.chosen E n hn).X.upper.w q) :
    let X:=ManuscriptFlags.chosen E n hn
    let f:=(M.integral X.D).naturalMap X.X.lower.w q (middle X.X.lower.w)
    ∃G : AddSubgroup (Coker f.toIntLinearMap),Nonempty (Coker f.toIntLinearMap ≃+ ZMod n × G) :=
  FlagLocalFamily.all_words E hn (specialize E M n hn) q reduced

theorem prime_power (p k : ℕ) [hp : Fact p.Prime] (hk : 1≤k) :
    let b : 2≤p^k:=hp.out.two_le.trans (Nat.le_pow (by omega))
    let X:=ManuscriptFlags.chosen E (p^k) b
    let t : Prime:=⟨p,hp.out⟩
    let P:=form E M (p^k) b t (dvd_pow_self p (by omega))
    X.D≤12*k*(p.log2+1) ∧
      LongestDecreasingBound (FlagLongest.word X.X.lower.w) 3 ∧ LongestDecreasingBound (FlagLongest.word X.X.upper.w) 3 ∧
      ∃i j,∃Q : (Fin P.rows→ℤ_[p])≃ₗ[ℤ_[p]](Fin P.rows→ℤ_[p]),
        ∃T : (Fin P.cols→ℤ_[p])≃ₗ[ℤ_[p]](Fin P.cols→ℤ_[p]),
          ∀v z,Q (P.M.mulVec v) z=if z=i then (p:ℤ_[p])^k*(T v j) else 0 :=
  FlagLocalFamily.prime_power (n:=p^k) E p k hk (specialize E M (p^k) (hp.out.two_le.trans (Nat.le_pow (by omega))))

end MuThree.Application.FlagUniformLocal
