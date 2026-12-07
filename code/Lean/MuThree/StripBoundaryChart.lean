import MuThree.StripBoundaryData

/-! Bijective physical chart for every ordered local free-boundary word and
for the three interior seam letters. -/
namespace MuThree.StripMass.Circuits
open WebMu WebMu.Revised WebMu.Revised.Algebra WebMu.Revised.Bar
open MuThree.StripMass.ColoredWords

theorem exterior_inverse (f : Frag) (z : Nat) (hz : z<3^(diagram f).free.length) :
    freeCode (diagram f) (freeWord (diagram f) z)=z ∧ validWord (diagram f).free.length (freeWord (diagram f) z)=true := by
  have h := List.all_eq_true.mp (chart_checked f) z (List.mem_range.mpr hz)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1

theorem exterior_onto (f : Frag) (w : WebMu.Word) (hw : validWord (diagram f).free.length w=true) :
    freeCode (diagram f) w<3^(diagram f).free.length ∧ freeWord (diagram f) (freeCode (diagram f) w)=w := by
  obtain ⟨len,ternary⟩:=(Bar.validWord_iff _ _).mp hw
  have hn : encode w<3^(diagram f).free.length := by simpa [←len] using ShortNorm.encode_bound w ternary
  have h := List.all_eq_true.mp (chart_checked f) (encode w) (List.mem_range.mpr hn)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have w_eq : decodeWord (diagram f).free.length (encode w)=w := len ▸ decodeWord_encode w ternary
  rw [w_eq] at h
  exact ⟨h.1.2,h.2⟩

theorem seam_exhaustive : (states.map (fun i : Fin 27 => seamInput cellData i.val)).Perm (completeWords 3) := by native_decide

private theorem perm_total {α : Type} (f : α→Poly) {l m : List α} (hm : l.Perm m) : total l f=total m f := by
  induction hm with
  | nil => rfl
  | cons a _ ih => rw [total_cons,total_cons,ih]
  | swap a b l => simp only [total_cons]; rw [←poly_add_assoc,poly_add_comm (f b) (f a),poly_add_assoc]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem physical_seam_sum (f : WebMu.Word→Poly) :
    total (completeWords 3) f=total states (fun j => f (seamInput cellData j)) := by
  rw [←perm_total f seam_exhaustive,total_map]

theorem valid_seam : ∀ i : Fin 27, validWord 3 (seamInput cellData i)=true := by decide

def tailWord : List Nat → Nat → WebMu.Word
  | [],z => freeWord rightData z
  | u::us,z => let w:=freeWord cellData u
               w.take 4 ++ (tailWord us z ++ w.drop 4)

def outerWord (u : Nat) (us : List Nat) (z : Nat) : WebMu.Word :=
  let w:=freeWord leftData u
  w.take 5 ++ (tailWord us z ++ w.drop 5)

theorem tail_valid (us : List Nat) (z : Nat) (hu : ∀ u∈us,u<729) (hz : z<59049) :
    validWord (inside us.length).length (tailWord us z)=true := by
  induction us with
  | nil => exact (exterior_inverse .right z hz).2
  | cons u us ih =>
    have hx := (exterior_inverse .cell u (hu u (by simp))).2
    have halves := Strip.valid_split 4 2 (freeWord cellData u) hx
    have ht := ih (fun y hy => hu y (by simp [hy]))
    change validWord (midTop ++ (inside us.length ++ midBottom)).length _ = true
    rw [List.length_append,List.length_append]
    exact validWord_append_local (n:=4) (m:=(inside us.length).length+2) halves.1 (validWord_append_local ht halves.2)

end MuThree.StripMass.Circuits
