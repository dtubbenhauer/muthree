import MuThree.StripOrdinaryCoordinates

/-! Recover the actual unique leading label from integer word moments; no
positivity hypothesis is needed. -/
namespace MuThree.StripMass
open WebMu WebMu.Laurent WebMu.Revised WebMu.Revised.Algebra WebMu.Revised.Bar
open WebMu.Revised.WebCanonical

private theorem tail_zero {α : Type} (ws : List α) (f : α→Int) (hz : (ws.map f).sum=0)
    (h : ∀ w∈ws,f w=0 ∨ f w=1) : ∀ w∈ws,f w=0 := by
  have pos (xs : List α) (p : ∀ w∈xs,0≤f w) : 0≤(xs.map f).sum := by
    induction xs with
    | nil => simp
    | cons a xs ih => have := p a (by simp); have := ih (fun w hw => p w (by simp [hw])); simp; omega
  induction ws with
  | nil => simp
  | cons a ws ih =>
    have ha := h a (by simp)
    have ht (w) (hw : w∈ws) := h w (by simp [hw])
    have nonnegative := pos ws (fun w hw => by have := ht w hw; omega)
    simp only [List.map_cons,List.sum_cons] at hz
    have az : f a=0 := by omega
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact az
    · exact ih (by omega) ht w hw

theorem unit_of_moments {α : Type} [DecidableEq α] (ws : List α) (unique : ws.Nodup) (f : α→Int)
    (linear : (ws.map f).sum=1) (squares : (ws.map (fun w => f w*f w)).sum=1) :
    ∃ c∈ws, ∀ w∈ws,f w=if w=c then 1 else 0 := by
  have eq (w : α) (hw : w∈ws) : f w=0 ∨ f w=1 := by
    apply zero_one_of_equal_moments (ws.map f) _ _ (List.mem_map_of_mem hw)
    simpa [List.map_map,Function.comp_def,linear] using squares
  clear squares
  induction ws with
  | nil => simp at linear
  | cons a ws ih =>
    obtain ⟨fresh,tail⟩:=List.nodup_cons.mp unique
    have h := eq a (by simp)
    have ht (w) (hw : w∈ws) := eq w (by simp [hw])
    simp only [List.map_cons,List.sum_cons] at linear
    rcases h with h0|h1
    · obtain ⟨c,hc,all⟩ := ih tail (by omega) ht
      refine ⟨c,by simp [hc],?_⟩
      intro w hw; rcases List.mem_cons.mp hw with rfl|hw
      · have ne : w≠c := fun e => fresh (e ▸ hc); simp [h0,ne]
      · exact all w hw
    · refine ⟨a,by simp,?_⟩
      have rest := tail_zero ws f (by omega) ht
      intro w hw; rcases List.mem_cons.mp hw with rfl|hw
      · simp [h1]
      · have ne : w≠a := fun e => fresh (e ▸ hw); simp [ne,rest w hw]

/-- For an actual bar-invariant spider circuit, a pair of scalar equations
on its full standard tensor basis determines its canonical basis vector. -/
theorem canonical_of_unit_moments (R : BarReferences) (A : AtomicCoordinates R)
    (W : WebCanonical.References R A.toCoordinateReferences) (s : Signs) (b : Circuit [] s)
    (basis : List (TensorWord s)) (complete : ∀ w,w∈basis) (unique : basis.Nodup)
    (bounded : ∀ w : TensorWord s, ∀ d, 0<d → coeff ((evalSparse b []).getD w.val []) d=0)
    (mass : (basis.map (fun w => coeff ((evalSparse b []).getD w.val []) 0)).sum=1)
    (norm : (basis.map (fun w => let z:=coeff ((evalSparse b []).getD w.val []) 0; z*z)).sum=1) :
    ∃ c : TensorWord s, circuitCoordinates R A.toCoordinateReferences b=(W.characterization s).canonical c := by
  obtain ⟨c,_,hc⟩ := unit_of_moments basis unique _ mass norm
  refine ⟨c,(W.characterization s).unique c _ (circuitCoordinates_fixed R A.toCoordinateReferences W b) ?_⟩
  constructor
  · intro w d hd; rw [circuitCoordinates_evaluation,coefficient_ofList]; exact bounded w d hd
  · intro w; rw [circuitCoordinates_evaluation,coefficient_ofList]; exact hc w (complete w)

end MuThree.StripMass
