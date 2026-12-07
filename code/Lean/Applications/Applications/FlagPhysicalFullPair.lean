import Applications.FlagDrawingInterpretation

/-! The actual mixed generators in the three selected integral drawings,
with their complete scalar ideals before any prime is chosen. -/
noncomputable section
namespace MuThree.Application.FlagPhysicalFullPair
open MuThree.MixedHom MuThree.BinaryGeometry.Pairing FlagDrawingInterpretation FlagPhysicalOrder
open PhysicalFoamOrder RedGenerators MuThree.SmallWebs.PigmentGeometry

private theorem full {n : ℕ} (B : Pair n) (ig : Generates B.P B.inc) (pg : Generates B.hom.opposite B.proj) :
    FullAt B.hom.pair B.inc B.proj n := by
  let m:=B.hom.compose B.proj B.inc
  have sign : m=(n:ℤ) ∨ m= -(n:ℤ) :=
    B.order.normalized.elim (fun h=>Or.inl h.2) (fun h=>Or.inr h.2)
  have value : m.natAbs=n := by rcases sign with h|h <;> simp [h]
  refine ⟨ig,pg,value,?_⟩
  intro v
  constructor
  · rintro ⟨q,i,rfl⟩
    obtain ⟨a,rfl⟩:=pg q
    obtain ⟨b,rfl⟩:=ig i
    change (n:ℤ)∣B.hom.compose (scale _ a B.proj) (scale _ b B.inc)
    rw [B.hom.left,B.hom.right]
    change (n:ℤ)∣a*(b*m)
    rcases sign with h|h
    · exact ⟨a*b,by rw [h];ring⟩
    · exact ⟨-(a*b),by rw [h];ring⟩
  · rintro ⟨a,rfl⟩
    rcases sign with h|h
    · exact ⟨scale _ a B.proj,B.inc,by rw [B.hom.pair.left,show B.hom.pair.scalar B.proj B.inc=m from rfl,h,mul_comm]⟩
    · exact ⟨scale _ (-a) B.proj,B.inc,by rw [B.hom.pair.left,show B.hom.pair.scalar B.proj B.inc=m from rfl,h,neg_mul_neg,mul_comm]⟩

private theorem flower_top : Prisms.Monic (smallMixed SmallWebs.flower) (2*(flowerDrawing.arcs:ℤ)) := by
  refine ⟨?_,by native_decide⟩
  intro t ht
  have h : (smallMixed SmallWebs.flower).all (fun a=>decide (a.1≤2*(flowerDrawing.arcs:ℤ)))=true := by native_decide
  exact of_decide_eq_true (List.all_eq_true.mp h t ht)

private theorem theta_top : Prisms.Monic (smallMixed SmallWebs.theta) (2*(thetaDrawing.arcs:ℤ)) := by
  refine ⟨?_,by native_decide⟩
  intro t ht
  have h : (smallMixed SmallWebs.theta).all (fun a=>decide (a.1≤2*(thetaDrawing.arcs:ℤ)))=true := by native_decide
  exact of_decide_eq_true (List.all_eq_true.mp h t ht)

theorem flower (B : SmallData SmallWebs.flower flowerDrawing) :
    let P:=flowerPair B; FullAt P.hom.pair P.inc P.proj 2 :=
  full _ (generators _ B.foam flower_top).1 (generators _ B.foam flower_top).2

theorem theta (B : SmallData SmallWebs.theta thetaDrawing) :
    let P:=thetaPair B; FullAt P.hom.pair P.inc P.proj 3 :=
  full _ (generators _ B.foam theta_top).1 (generators _ B.foam theta_top).2

theorem selected {S : FlagWeightTheory.SchubertTheory} {L : FlagPhysicalFamily.Literature S}
    {F : Realization} (E : Charts F L) : ∀ n (hn : 2≤n),
    let B:=(FlagDrawingInterpretation.selected E n hn).pair; FullAt B.hom.pair B.inc B.proj n
  | 0,hn => by omega
  | 1,hn => by omega
  | 2,_ => flower F.small₂
  | 3,_ => theta F.small₃
  | k+4,_ => UniversalBinary.binary_full F.digon _ (by omega) (F.words _).foam (F.words _).terms

end MuThree.Application.FlagPhysicalFullPair
