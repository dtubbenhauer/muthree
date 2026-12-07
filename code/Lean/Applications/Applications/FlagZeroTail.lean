import Applications.FlagPhysicalFamily

/-! The 3r-slot skew Howe action in §4C. Zero-padding the signed
boundary produces exactly the same active words as the two-arm
A_(2r-1) quiver. Every generator on a word using a padded color
vanishes by the weight and the corner relations of the KLR algebra. -/
noncomputable section
namespace MuThree.Application.FlagZeroTail
open FlagPhysicalFamily FlagKwon FlagOriginal FlagTableSize CyclotomicFoams

def root (r : ℕ) (ν : List ℕ) (j : ℕ) := 3*min r (j+1)-(ν.take (j+1)).sum
def padded (r : ℕ) (ν : List ℕ) := ν++List.replicate r 0

private theorem zeros (r j : ℕ) (ν : List ℕ) :
    ((padded r ν).take j).sum=(ν.take j).sum := by simp [padded,List.take_append]

theorem inactive {r j : ℕ} {ν : List ℕ} (h : SignedContent r ν) (large : 2*r≤j+1) :
    root r (padded r ν) j=0 := by
  have bound : ν.length≤j+1:=h.slots ▸ large
  rw [root,zeros,List.take_of_length_le bound,h.total,Nat.min_eq_left (by omega)]
  omega

theorem active {r : ℕ} {ν : List ℕ} (h : SignedContent r ν) (u : FlagPhysicalCut.Label r ν)
    (j : Fin (2*r-1)) : root r (padded r ν) j.val=beta u.val j := by
  have within:=j.isLt
  have prefixSum: (List.range' 1 (j.val+1)).map u.val.cols.flatten.count=ν.take (j.val+1) := by
    apply List.ext_getElem
    · simp [h.slots];omega
    · intro i hi _
      simp only [List.length_map,List.length_range'] at hi
      have eqn:=u.property ⟨i,by omega⟩
      have bound:i<ν.length:=by rw [h.slots];omega
      simp only [List.getElem?_eq_getElem bound,Option.getD_some] at eqn
      simpa [List.getElem_range',Nat.add_comm] using eqn
  simp only [root,zeros,beta,prefixSum]

variable {r n : ℕ} {ν : List ℕ}
def extend (w : Seq (2*r-1) n) : Seq (3*r-1) n :=
  fun j=>⟨(w j).val, Nat.lt_of_lt_of_le (w j).isLt (by omega)⟩

def Active (w : Seq (3*r-1) n) := ∀i,(w i).val<2*r-1

def words : Seq (2*r-1) n ≃ {w : Seq (3*r-1) n // Active w} where
  toFun w:=⟨extend w,fun j=>(w j).isLt⟩
  invFun w:=fun i=>⟨(w.val i).val,w.property i⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem letters {R : Type} [Ring R] {e : ℕ→Bool} {a : Gen (3*r-1) n→R}
    (h : SignedContent r ν) (A : KLR e (fun i=>root r (padded r ν) i.val) a)
    (w : Seq (3*r-1) n) (bad : ¬Active w) :
    a (.idem w)=0 ∧ (∀j,a (.dot w j)=0) ∧ ∀s,a (.cross w s)=0 := by
  classical
  obtain ⟨j,out⟩:=(Classical.not_forall.mp bad)
  have freq : 0<(Finset.univ.filter (fun i=>w i=w j)).card := Finset.card_pos.mpr ⟨j,by simp⟩
  have zero:=inactive h (j:=(w j).val) (by omega)
  have idem:=A.weight w (w j) (by omega)
  refine ⟨idem,fun i=>?_,fun s=>?_⟩
  · simpa [idem] using (A.dot_corner w i).symm
  · simpa [idem] using (A.cross_corner w s).symm

end MuThree.Application.FlagZeroTail
