import MuThree.StripBoundaryChart
import MuThree.StripJetLaurent

/-! Actual signed spider coordinates of the whole clockwise all-top chain,
for arbitrary many insertions and arbitrary external pigment words. -/
namespace MuThree.StripMass.Circuits
open WebMu WebMu.Revised WebMu.Revised.Algebra WebMu.Revised.Bar
open MuThree.StripMass.ColoredWords MuThree.StripMass.LocalMoments MuThree.StripMass.JetLaurent
open MuThree.StripMoments MuThree.StripMass.Rows

private theorem end_coordinate (z : Nat) (i : Fin 27) (b : Bool) :
    MuThree.StripMoments.coordinate states b boundaryState [layer rightCap] [z] i=entryJet rightCap z i 0 := by
  have terminal (j : Fin 27) : prod (entryJet rightCap z i j) (boundaryState j)=
      if j=0 then entryJet rightCap z i j else zero := by
    by_cases h : j=0 <;> simp [h,boundaryState,prod,ColoredWords.one,zero]
  have mem : (0:Fin 27)∈states := List.mem_ofFn.mpr ⟨0,rfl⟩
  cases b <;> change sum states (fun j => prod (entryJet rightCap z i j) (boundaryState j))=_ <;>
    rw [funext terminal,delta_sum states (ranges_distinct _) 0,if_pos mem]

private theorem jet_comm (u v : Jet) : prod u v=prod v u := by
  cases u; cases v; simp [prod,Jet.mk.injEq,Int.mul_comm]; omega

/-- The raw highest degree at the incoming seam is its potential. The
corresponding three-degree jet equals the independent colored-word evaluation. -/
theorem signed_tail_word (R : BarReferences) (A : AtomicCoordinates R) (us : List Nat) (z : Nat)
    (hu : ∀ u∈us,u<729) (hz : z<59049) (i : Fin 27) (b : Bool) :
    let p:=Circuits.coordinate (signedTail us.length) (seamInput cellData i) (tailWord us z)
    below p (potential i) ∧ atHeight p (potential i)=
      MuThree.StripMoments.coordinate states b boundaryState (pieces us.length) (us++[z]) i := by
  induction us generalizing i with
  | nil =>
    have data := clockwise_jet .right i.val z 0 i.isLt hz (by decide)
    have raw : chartWord rightData z 0=freeWord rightData z := by
      unfold chartWord; change _ ++ ([]++_)=_; simp
    dsimp only [diagram,fragment] at data
    have gain : coordGain rightData i 0=potential i := by change potential i-0=_; omega
    rw [gain] at data
    change (∀ t∈(evalSparse (web rightData) (seamInput cellData i)).getD (chartWord rightData z 0) [],t.1≤potential i) ∧
      jetAt ((evalSparse (web rightData) (seamInput cellData i)).getD (chartWord rightData z 0) []) (potential i)=
        entryJet rightCap z i 0 at data
    rw [raw] at data
    refine ⟨upper_of_raw _ _ data.1,?_⟩
    exact data.2.trans (end_coordinate z i b).symm
  | cons u us ih =>
    have validU := (exterior_inverse .cell u (hu u (by simp))).2
    have halves := Strip.valid_split 4 2 (freeWord cellData u) validU
    have tailok : ∀ v∈us,v<729 := fun v hv => hu v (by simp [hv])
    let ext:=freeWord cellData u
    let p := fun j : Fin 27 => Circuits.coordinate (signedTail us.length) (seamInput cellData j) (tailWord us z)
    let q := fun j : Fin 27 => (evalSparse (web cellData) (seamInput cellData i)).getD (chartWord cellData u j) []
    have equation : Circuits.coordinate (signedTail (u::us).length) (seamInput cellData i) (tailWord (u::us) z)=
        total states (fun j => p j*ofList (q j)) := by
      rw [tailWord,List.length_cons,signed_recursion R A us.length _ _ _ _ (valid_seam i) halves.1 (tail_valid us z tailok hz) halves.2,
          physical_seam_sum]
      rfl
    have known (j : Fin 27) := ih tailok j
    have localData (j : Fin 27) := clockwise_jet .cell i.val u j.val i.isLt (hu u (by simp)) j.isLt
    have bounded_product (j : Fin 27) :
        below (p j*ofList (q j)) (potential i) ∧ atHeight (p j*ofList (q j)) (potential i)=
          prod (entryJet middleCell u i j)
            (MuThree.StripMoments.coordinate states b boundaryState (pieces us.length) (us++[z]) j) := by
      have data := localData j
      change (∀ t∈q j,t.1≤potential i-potential j) ∧ jetAt (q j) (potential i-potential j)=entryJet middleCell u i j at data
      have result := product_bounded (p j) (q j) (potential j) (potential i-potential j) (known j).1 data.1
      rw [show potential j+(potential i-potential j)=potential i by omega] at result
      refine ⟨result.1,?_⟩
      rw [result.2,(known j).2,jet_comm]
      exact congrArg (fun t => prod t _) data.2
    dsimp only
    rw [equation]
    refine ⟨total_upper _ _ _ (fun j _ => (bounded_product j).1),?_⟩
    rw [total_proj]
    apply sum_eq
    intro j _
    cases b <;> exact (bounded_product j).2

/-- No remaining seam degree shift at the two outer caps. -/
theorem signed_closed_word (R : BarReferences) (A : AtomicCoordinates R) (u : Nat) (us : List Nat) (z : Nat)
    (hu : u<6561) (hm : ∀ v∈us,v<729) (hz : z<59049) (b : Bool) :
    let p:=Circuits.coordinate (signed us.length) [] (outerWord u us z)
    below p 0 ∧ atHeight p 0=MuThree.StripMoments.coordinate states b boundaryState
      (chain us.length) (u::(us++[z])) 0 := by
  have validU := (exterior_inverse .left u hu).2
  have halves := Strip.valid_split 5 3 (freeWord leftData u) validU
  let p:=fun j : Fin 27 => Circuits.coordinate (signedTail us.length) (seamInput cellData j) (tailWord us z)
  let q:=fun j : Fin 27 => (evalSparse (web leftData) []).getD (chartWord leftData u j) []
  have equation : Circuits.coordinate (signed us.length) [] (outerWord u us z)=total states (fun j => p j*ofList (q j)) := by
    rw [outerWord,closed_recursion R A us.length _ _ _ halves.1 (tail_valid us z hm hz) halves.2,physical_seam_sum]
    rfl
  have known (j : Fin 27) := signed_tail_word R A us z hm hz j b
  have bound (j : Fin 27) : below (p j*ofList (q j)) 0 ∧ atHeight (p j*ofList (q j)) 0=
      prod (entryJet leftCap u 0 j) (MuThree.StripMoments.coordinate states b boundaryState (pieces us.length) (us++[z]) j) := by
    have data:=clockwise_jet .left 0 u j.val (by decide) hu j.isLt
    change (∀ t∈q j,t.1≤0-potential j) ∧ jetAt (q j) (0-potential j)=entryJet leftCap u 0 j at data
    have result:=product_bounded (p j) (q j) (potential j) (0-potential j) (known j).1 data.1
    rw [show potential j+(0-potential j)=0 by omega] at result
    refine ⟨result.1,?_⟩
    rw [result.2,(known j).2,jet_comm]
    exact congrArg (fun t => prod t _) data.2
  dsimp only; rw [equation]
  refine ⟨total_upper _ _ _ (fun j _ => (bound j).1),?_⟩
  rw [total_proj]; apply sum_eq; intro j _
  cases b <;> exact (bound j).2

end MuThree.StripMass.Circuits
