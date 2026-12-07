import MuThree.BinaryHubCoordinates
import MuThree.BinaryGeometryIntegerPairings
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! The degree of the *actual* binary reduction using the locally graded
red zips, digon zips and circle caps. The two opposite banks of every
contact form a single numbered edge, and the unmarked corners are in
bijection with the internal chords. -/
noncomputable section
namespace MuThree.Application.BinaryFoamDegree
open BinaryRail BinaryGeometry BinaryGeometry.Cells BinaryGeometry.Numbering BinaryGeometry.Disk
open BinaryGeometry.FoamSites BinaryGeometry.FoamMovie BinaryGeometry.PhysicalMinimal
open BinaryGeometry.MarkedCensus BinaryGeometry.Marked BinaryGeometry.Matching BinaryGeometry.HubCoordinates

private def cornerEquiv (p : Layout) : NamedFree p ≃ Exposed (binary p) :=
  ⟨exposedKey p,nameOf p,name_exposed p,named_inverse p⟩

private def contactEquiv (p : Layout) : Contact p ≃ Edge p :=
  ⟨contactEdge p,edgeContact p,contact_edge p,edge_contact p⟩

abbrev Unmarked (p : Layout) := {x : NamedFree p // keyMark x.val=false}

def unmark (p : Layout) : (j : Join) → p.validJoin j → Unmarked p
  | .rung j,h => if lt : j<p.gaps then ⟨⟨.top j 0,⟨lt,Nat.zero_le _⟩⟩,rfl⟩
                 else ⟨⟨.cap true 0,by change 0<5; decide⟩,rfl⟩
  | .ear j k,h => ⟨⟨.top j (k+1),⟨h.1,h.2⟩⟩,rfl⟩

private def chord (p : Layout) : (k : FreeKey) → validFree p k → keyMark k=false → NamedJoin p
  | .top j 0,h,_ => ⟨.rung j,h.1.le⟩
  | .top j (k+1),h,_ => ⟨.ear j k,⟨h.1,h.2⟩⟩
  | .cap true 0,_,_ => ⟨.rung p.gaps,Nat.le_refl _⟩

def chordEquiv (p : Layout) : NamedJoin p ≃ Unmarked p where
  toFun j := unmark p j.val j.property
  invFun x := chord p x.val.val x.val.property x.property
  left_inv j := by
    dsimp only
    rcases j with ⟨j,h⟩; cases j with
    | rung j =>
      by_cases lt : j<p.gaps
      · have e : unmark p (.rung j) h=⟨⟨.top j 0,⟨lt,Nat.zero_le _⟩⟩,rfl⟩ := dif_pos lt
        rw [e];rfl
      · have e : j=p.gaps := by change j≤p.gaps at h;omega
        have q : unmark p (.rung j) h=⟨⟨.cap true 0,by change 0<5;decide⟩,rfl⟩ := dif_neg lt
        rw [q];exact Subtype.ext (congrArg Join.rung e.symm)
    | ear j k => rfl
  right_inv x := by
    rcases x with ⟨⟨k,h⟩,hm⟩
    cases k with
    | top j t => cases t <;> simp [unmark,chord,h.1]
    | cap b k => cases b <;> cases k <;> simp [keyMark] at hm <;> simp [unmark,chord]
    | _ => simp [keyMark] at hm

def markedSplit (p : Layout) : NamedFree p ≃ MarkedCorner p ⊕ Unmarked p where
  toFun k := if h : keyMark k.val=true then .inl ⟨exposedKey p k,(marks_key p k).trans h⟩
             else .inr ⟨k,Bool.eq_false_iff.mpr h⟩
  invFun
    | .inl x => nameOf p x.val
    | .inr x => x.val
  left_inv k := by
    by_cases h : keyMark k.val=true
    · simpa only [dif_pos h] using name_exposed p k
    · simp only [dif_neg h]
  right_inv x := by
    cases x with
    | inl x =>
      have h := (marks_key p (nameOf p x.val)).symm
      rw [named_inverse] at h
      simp [h,x.property,named_inverse]
    | inr x => simp [x.property]

def rosterType (r : Roster A) : Fintype A := by
  classical
  exact Fintype.ofList r.items r.full

private theorem roster_length (r : Roster A) [Fintype A] : r.items.length=Fintype.card A := by
  classical
  have e : r.items.toFinset=Finset.univ := Finset.eq_univ_of_forall (fun x => List.mem_toFinset.mpr (r.full x))
  exact (List.toFinset_card_of_nodup r.distinct).symm.trans (congrArg Finset.card e)

def grade {p : Layout} : Event p → Int | .red _ | .digon _ => 1 | .cap _ => -2

theorem movie_grade (w : List Move) : ((itinerary w).map grade).sum=0 := by
  classical
  let p := ofWord w
  letI := rosterType (contactRoster w)
  letI := rosterType (markedRoster w)
  letI := rosterType (cornerRoster w)
  letI := Fintype.ofEquiv (Exposed (binary p)) (cornerEquiv p).symm
  letI := Fintype.ofEquiv (Unmarked p) (chordEquiv p).symm
  have edge := Fintype.card_congr (contactEquiv p)
  have sub := Fintype.card_congr (markedSplit p)
  rw [Fintype.card_sum] at edge sub
  have corners := Fintype.card_congr (cornerEquiv p)
  have internal := Fintype.card_congr (chordEquiv p)
  have C := roster_length (contactRoster w)
  have M := roster_length (markedRoster w)
  have V := roster_length (cornerRoster w)
  have balance : (contactRoster w).items.length+(markedRoster w).items.length=2*(cornerRoster w).items.length := by
    change (contactRoster w).items.length=Fintype.card (Contact p) at C
    change (markedRoster w).items.length=Fintype.card (MarkedCorner p) at M
    change (cornerRoster w).items.length=Fintype.card (Exposed (binary p)) at V
    omega
  simp only [itinerary,List.map_append,List.map_map,List.sum_append]
  have constant {T : Type} (l : List T) (k : Int) : (l.map (fun _=>k)).sum=(l.length:Int)*k := by
    induction l with
    | nil => simp
    | cons a l ih => simp [add_mul];ring
  change ((_ : List (Contact p)).map (fun _=>(1:Int))).sum + ((_ : List (MarkedCorner p)).map (fun _=>(1:Int))).sum +
    ((_ : List (Exposed (binary p))).map (fun _=>(-2:Int))).sum=0
  rw [constant,constant,constant]
  omega

end MuThree.Application.BinaryFoamDegree
