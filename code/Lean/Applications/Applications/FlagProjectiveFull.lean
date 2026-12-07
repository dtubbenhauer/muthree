import Applications.GradedWords
import Applications.FlagScalar
import Applications.FlagOriginal
import Applications.ParityLabels

/-! The graded cyclotomic quotient is full on *all* the actual homogeneous
Karoubi matrix corners of Dynkin projectives, over the complete valuation
ring as well as over a field. -/
noncomputable section
namespace MuThree.Application.FlagProjectiveFull
open CategoryTheory GradedWords FlagScalar FlagOriginal FlagKwon

variable {A B : Type} [Ring A] [Ring B] {G : Grading A} {H : Grading B}

theorem homogeneous_lift (q : A→+*B) (onto : Function.Surjective q) (hom : preserves G H q)
    (src : Direct G) (dst : Direct H) (d : ℤ) (y : B) (hy : y∈H.part d) :
    ∃x∈G.part d,q x=y := by
  classical
  obtain ⟨x,hx⟩:=onto y
  obtain ⟨s,eqn⟩:=src.total x
  let t:=∑k∈s,if d=k then src.proj k x else 0
  refine ⟨t,?_ ,?_⟩
  · apply AddSubgroup.sum_mem
    intro k _
    by_cases eq : d=k
    · simpa only [if_pos eq,eq] using src.piece k x
    · rw [if_neg eq]; exact (G.part d).zero_mem
  · have project (k : ℤ) : dst.proj d (q (src.proj k x))=if d=k then q (src.proj k x) else 0 :=
      dst.component _ _ _ (hom _ _ (src.piece _ _))
    calc
      q t = ∑k∈s,dst.proj d (q (src.proj k x)) := by simp [t,project,apply_ite q]
      _ = dst.proj d (q x) := by rw [←map_sum,←map_sum,eqn]
      _ = y := by rw [hx,dst.component _ _ _ hy,if_pos rfl]

theorem full (q : A→+*B) (onto : Function.Surjective q) (hom : preserves G H q)
    (src : Direct G) (dst : Direct H) : (change q hom).Full := by
  constructor
  intro X Y M
  let g := fun i j=> (G.part (X.shift j-Y.shift i) : Set A)
  let h := fun i j=> (H.part (X.shift j-Y.shift i) : Set B)
  let mat : Matrix (Fin Y.rank) (Fin X.rank) B:=M.matrix
  have fixed : corner (X.e.map q) (Y.e.map q) mat := by
    change (Y.e.map q)*mat*(X.e.map q)=mat
    rw [show Y.e.map q*mat=mat from M.target,show mat*X.e.map q=mat from M.source]
  obtain ⟨T,deg,keep,image⟩:=quotient_corner q X.e Y.e X.idem Y.idem g h
    (fun i j y hy=>homogeneous_lift q onto hom src dst _ _ hy)
    (fun T grad=>homogeneous_mul G (homogeneous_mul G Y.homogeneous grad) X.homogeneous)
    mat M.homogeneous fixed
  have left : Y.e*T=T := by
    change Y.e*T*X.e=T at keep
    calc
      Y.e*T = Y.e*(Y.e*T*X.e) := congrArg (Y.e*·) keep.symm
      _ = T := by rw [←Matrix.mul_assoc,←Matrix.mul_assoc,Y.idem,keep]
  have right : T*X.e=T := by
    change Y.e*T*X.e=T at keep
    simpa [left] using keep
  exact ⟨⟨T,deg,left,right⟩,Hom.ext image⟩

open scoped TensorProduct
/-- No characteristic or divisibility hypothesis is required for the
coefficient extension of the ordinary-to-cyclotomic quotient. -/
def quotientAt {r : ℕ} (T : Rectangle r 3) (O : Type) [CommRing O] :=
  (FlagInflation.scalarQuotient (quotient T) O).toRingHom

set_option maxHeartbeats 1600000 in
theorem full_klr {r : ℕ} (T : Rectangle r 3) (O : Type) [CommRing O]
    (G : Grading (O ⊗[ℤ] FlagInflation.Dynkin (2*r-1) (strands T) (CyclotomicFoams.toSink r) (beta T)))
    (H : Grading (O ⊗[ℤ] FoamWordComparison.Source (2*r-1) (strands T) (CyclotomicFoams.toSink r) (beta T) (CyclotomicFoams.coefficient r)))
    (hom : preserves G H (quotientAt T O)) (src : Direct G) (dst : Direct H) :
    (change (quotientAt T O) hom).Full :=
  full (G:=G) (H:=H) (quotientAt T O) (FlagInflation.scalar_onto _ _ (FlagInflation.quotient_onto (n:=strands T)
    (CyclotomicFoams.toSink r) (beta T) (CyclotomicFoams.coefficient r))) hom src dst

end MuThree.Application.FlagProjectiveFull
