import MuThree.OrdinaryNegativeLegs

/-! The actual cyclic boundary condition. Starting at one leg of each
physical gray pair, advance to the next ray in that vertex rotation,
cross exactly one short material edge and advance by the rotation there.
The result is the other free ray. Hence there is no intervening boundary
leg in that direction, independently of how the perimeter is numbered.
-/
namespace MuThree.OrdinaryConsecutive
open OrdinaryMixed OrdinaryNegativeLegs
open StripAxial (Chart Frame chartAt)
open Double.Diagram (rot)

def walk (c:Chart) (i:Nat) := let f:=frame c;let j:=rot f.bound i
  decide (f.bound≤f.other j ∧ (f.name j).free=false ∧ rot f.bound (f.other j)=f.other i)
def checks (c:Chart) := let f:=frame c;∀ i:Fin f.graph.size,f.bound≤i.val → (f.name i).free=true →
  walk c i=true ∨ walk c (f.other i)=true
instance (c:Chart) : Decidable (checks c) := by unfold checks;infer_instance

set_option maxRecDepth 50000 in
private theorem finite : StripSix.options.all (fun w=>StripSix.options.all (fun e=>decide (checks ⟨w,e⟩)))=true := by native_decide

theorem local_boundary (c:Chart) : checks c :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp finite c.west (StripSix.all_options _)) c.east (StripSix.all_options _))

theorem in_slab {ms:List Bool} (d:Dart ms) (h:(frameAt ms d.place).bound≤(frameAt ms d.place).other d.index) :
    partner d=⟨d.place,(frameAt ms d.place).other d.index,d.present,h,other_lt ms d.place d.valid⟩ := by
  let f:=frameAt ms d.place
  have both:¬(d.index<f.west ∨ f.other d.index<f.west):=by
    have a:=d.body;change f.west+f.east≤d.index at a;change f.west+f.east≤f.other d.index at h;omega
  have here:=(local_data ms d.place ⟨d.index,d.valid⟩).2.2.2.1
  change (if d.index<f.west ∨ f.other d.index<f.west then _ else across (f.name d.index)=f.name (f.other d.index)) at here
  apply address_injective;rw [physical_partner]
  exact (across_shift _ _).trans (congrArg (StripAxial.shift d.place) (by simpa only [if_neg both] using here))

def Free {ms:List Bool} (d:Dart ms) := ((frameAt ms d.place).name d.index).free
def NextBoundary {ms:List Bool} (d:Dart ms) := Free (turn d)=false ∧ turn (partner (turn d))=partner d

private theorem globalWalk {ms:List Bool} (d:Dart ms) (gray:Free d=true) (yes:walk (chartAt ms d.place) d.index=true) :
    NextBoundary d := by
  let f:=frameAt ms d.place
  obtain ⟨bound,material,endAt⟩:=of_decide_eq_true yes
  obtain ⟨bnd,_,_,_,_⟩:=paired_here (chartAt ms d.place) ⟨d.index,d.valid⟩ d.body gray
  refine ⟨material,?_⟩
  rw [in_slab (turn d) bound,in_slab d bnd]
  apply Dart.ext
  · rfl
  · exact endAt

theorem actual_successors {ms:List Bool} (d:Dart ms) (gray:Free d=true) :
    NextBoundary d ∨ NextBoundary (partner d) := by
  let c:=chartAt ms d.place
  obtain ⟨bnd,_,back,_,_⟩:=paired_here c ⟨d.index,d.valid⟩ d.body gray
  rcases local_boundary c ⟨d.index,d.valid⟩ d.body gray with left|right
  · exact Or.inl (globalWalk d gray left)
  · refine Or.inr (globalWalk (partner d) ?_ ?_)
    · rw [in_slab d bnd];exact back
    · rw [in_slab d bnd];exact right

end MuThree.OrdinaryConsecutive
