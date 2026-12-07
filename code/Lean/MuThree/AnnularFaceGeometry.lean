import MuThree.AnnularSweeps

/-! Appendix B's annular transfer diagram, after suppression of bivalent
points. In one sweep the moving strand is a horizontal rail. At each
station with occupied background it has an incoming bridge at the merger
and an outgoing bridge at the splitter. At station zero the departing
and returning ends of a complete sweep are joined by the stationary
strand. The partial sweep is an open path. -/
set_option Elab.async false
namespace MuThree.Annular.Faces
open MuThree.Annular

/-- Incoming and outgoing refer to the radial direction, from the inner
boundary to the outer boundary. -/
inductive Leg | inward | outward deriving DecidableEq,Repr,Inhabited
open Leg
abbrev Node := Nat × Leg

def period (m:Nat) := 2*m-1
def stop (m:Nat) := 2*m-2-m%2

def fActive (m t i:Nat) : Prop := i=0 ∨ m-t≤i ∧ i<m
def bActive (m t i:Nat) : Prop := i<m+t ∨ i=stop m
instance (m t i:Nat) : Decidable (fActive m t i) := by unfold fActive;infer_instance
instance (m t i:Nat) : Decidable (bActive m t i) := by unfold bActive;infer_instance

theorem stop_eq (m:Nat) : stop m=pause m := rfl
theorem stop_range {m:Nat} (hm:4≤m) : m<stop m ∧ stop m<period m := by
  unfold stop period;omega

/-- Whether there is a stationary strand just before and just after an
ordinary station is exactly the original transfer mass test. The source
splitter is trivalent iff something stays behind. The target merger is
trivalent iff something was already there. -/
theorem move_valencies (background:State) (src dst amount:Nat) (shade:Int)
    (positive:0<amount) (apart:src≠dst) :
    let before:=deposit background src shade amount
    0<(before src).mass ∧ (amount<(before src).mass ↔ 0<(background src).mass) ∧
    (0<(before dst).mass ↔ 0<(background dst).mass) := by
  simp [deposit,apart.symm,plus,block];omega

/-- Incoming legs of a full sweep are supplied by exactly the stations
listed here. The extra moving bundle at 0 is counted in the total
state, while the vertical return along 0 survives because the background
there is nonempty. -/
theorem f_occupancy (m t i:Nat) (ok:t+1≤m) :
    (0<(forwardFrame m t i).mass ↔ fActive m t i) ∧
    (0<(forwardState m t i).mass ↔ fActive m t i) := by
  unfold forwardState deposit forwardFrame fActive
  by_cases z:i=0
  · subst i;simp [plus,block];omega
  · by_cases h:m-1-t<i ∧ i<m <;> simp [z,h,plus,block,vacant] <;> omega

theorem b_occupancy (m t i:Nat) (ok:2≤m) :
    (0<(backFrame m t i).mass ↔ bActive m t i) ∧
    (0<(backState m t i).mass ↔ bActive m t i) := by
  have nz:0≠pause m:=by unfold pause lastPos;omega
  by_cases z:i=0
  · subst i;simp [backState,backFrame,deposit,bActive,stop_eq,nz,plus,block];omega
  · unfold backState deposit backFrame bActive
    rw [if_neg z,if_neg z,←stop_eq]
    by_cases p:i=stop m <;> by_cases a:1≤i ∧ i<m+t <;>
      simp [p,a,plus,block,vacant] <;> omega

theorem f_after (m t i:Nat) (h:t+2≤m) :
    (0<(forwardSweeps m t i).mass ↔ fActive m t i) ∧
    (0<(forwardSweeps m (t+1) i).mass ↔ fActive m (t+1) i) := by
  rw [after_forward m t (by omega),after_forward m (t+1) (by omega)]
  exact ⟨(f_occupancy _ _ _ (by omega)).2,(f_occupancy _ _ _ (by omega)).2⟩

theorem b_after (m t i:Nat) (h:t+2≤m) :
    (0<(backwardSweeps m t i).mass ↔ bActive m t i) ∧
    (0<(backwardSweeps m (t+1) i).mass ↔ bActive m (t+1) i) := by
  rw [after_backward m t (by omega) (by omega),after_backward m (t+1) (by omega) (by omega)]
  exact ⟨(b_occupancy _ _ _ (by omega)).2,(b_occupancy _ _ _ (by omega)).2⟩

/-- The horizontal rail meets the target of one transfer, then the
source of the next transfer. Along increasing columns, a forward sweep
therefore visits inward, outward at nonzero sites and outward, inward
at its seam. A backward sweep gives the reverse order. -/
def key (forward:Bool) (i:Nat) (side:Leg) :=
  2*i + match forward, decide (i=0), side with
    | true,true,inward | true,false,outward | false,true,outward | false,false,inward=>1
    | _,_,_=>0

/-- Open cyclic interval cut out by two bridge endpoints. -/
def between (a b x:Nat) : Prop := if a<b then a<x ∧ x<b else a<x ∨ x<b
instance (a b x:Nat) : Decidable (between a b x) := by unfold between;infer_instance

def railBetween (forward:Bool) (onRail:Leg) (a b:Nat) (other:Leg) (i:Nat) : Prop :=
  between (key forward a onRail) (key forward b onRail) (key forward i other)
instance (fw:Bool) (s:Leg) (a b:Nat) (r:Leg) (i:Nat) : Decidable (railBetween fw s a b r i) := by
  unfold railBetween;infer_instance

def fStops (m t:Nat) : List Nat := 0::List.range' (m-t) t
def bStops (m t:Nat) : List Nat :=
  List.range (m+t) ++ (if m+t≤stop m then [stop m] else [])
theorem f_stops (m t i:Nat) (ht:t≤m) : i∈fStops m t ↔ fActive m t i := by
  simp [fStops,fActive,List.mem_range'_1];omega
theorem b_stops (m t i:Nat) : i∈bStops m t ↔ bActive m t i := by
  by_cases e:m+t≤stop m <;> simp [bStops,bActive,e] <;> omega

/-- At a full radial band each face starts at one of its vertical
bridges and next reaches the following bridge in the circular order.
At the two capped boundaries every sector touches the cap. -/
def fNext (m t a:Nat) :=
  if a=0 then m-(t+1) else if a+1<m then a+1 else 0
def bNext (m t a:Nat) :=
  if a<m+t then a+1 else if a=m+t ∧ a<stop m then stop m else 0

theorem f_adjacent {m t a:Nat} (ok:t+3≤m) (station:fActive m (t+1) a) :
    let b:=fNext m t a
    b≠a ∧ fActive m (t+1) b ∧ ∀i,fActive m (t+1) i → ¬between a b i := by
  dsimp only
  unfold fActive fNext between at *
  (repeat' split) <;> refine ⟨by omega,by omega,fun i h=>by omega⟩

theorem b_adjacent {m t a:Nat} (ok:4≤m) (ht:t+3≤m) (station:bActive m (t+1) a) :
    let b:=bNext m t a
    b≠a ∧ bActive m (t+1) b ∧ ∀i,bActive m (t+1) i → ¬between a b i := by
  have s:=stop_range ok
  unfold stop at *
  dsimp only
  unfold bActive bNext between stop at *
  (repeat' split) <;> refine ⟨by omega,by omega,fun i h=>by omega⟩

end MuThree.Annular.Faces
