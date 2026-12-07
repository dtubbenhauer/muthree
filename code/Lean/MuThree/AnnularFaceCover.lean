import MuThree.AnnularFaceOrbits
import MuThree.AnnularFaceMoves

/-! Bijection between interior face walks and the radial sectors counted
in the announced formulas. Every orientation of every internal bridge
occurs in exactly one face. -/
set_option Elab.async false
namespace MuThree.Annular.Faces
open Leg

inductive Sector
  | forward (sweep site:Nat)
  | lower (site:Nat)
  | upper (site:Nat)
  | mixed
  | backward (sweep site:Nat)
  deriving Repr,DecidableEq,Inhabited

def rightSite (m:Nat) : BandKind→Nat→Nat
  | .forward t,a=>fNext m t a
  | .lower,a=>a+1
  | .upper,a=>upEnd m a
  | .backward t,a=>bNext m t a
def pair (m:Nat) (b:BandKind) (a:Nat) : List Wire := [⟨b,a,true⟩,⟨b,rightSite m b a,false⟩]
def orbit (m:Nat) : Sector→List Wire
  | .forward t a=>pair m (.forward t) a
  | .lower a=>pair m .lower a
  | .upper a=>pair m .upper a
  | .mixed=>[⟨.lower,m-1,true⟩,⟨.upper,stop m,true⟩,⟨.upper,0,false⟩,⟨.lower,0,false⟩]
  | .backward t a=>pair m (.backward t) a
def closedSteps (m:Nat) : List Wire→Prop
  | []=>False
  | w::ws=>∀u v,(u,v)∈(w::ws).zip (ws++[w]) → FirstReturn m u v

def validSector (m:Nat) : Sector→Prop
  | .forward t a=>t+3≤m ∧ fActive m (t+1) a
  | .lower a=>a+1<m
  | .upper a=>a<m
  | .mixed=>True
  | .backward t a=>t+3≤m ∧ bActive m (t+1) a
def validWire (m:Nat) (w:Wire) :=
  match w.band with
  | .forward t=>t+3≤m ∧ fActive m (t+1) w.site
  | .lower=>w.site<m
  | .upper=>w.site<m ∨ w.site=stop m
  | .backward t=>t+3≤m ∧ bActive m (t+1) w.site

private theorem two_cycle {m a b} (left:FirstReturn m a b) (right:FirstReturn m b a) : closedSteps m [a,b] := by
  intro u v h
  simp at h;rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact left;exact right

theorem orbit_is_face (m:Nat) (hm:4≤m) (f:Sector) (ok:validSector m f) :
    closedSteps m (orbit m f) := by
  cases f with
  | forward t a=>have h:=forward_turns ok.1 ok.2;exact two_cycle h.1 h.2
  | backward t a=>have h:=backward_turns hm ok.1 ok.2;exact two_cycle h.1 h.2
  | lower a=>have h:=lower_turns hm ok;exact two_cycle h.1 h.2
  | upper a=>have h:=upper_turns hm ok;exact two_cycle h.1 h.2
  | mixed=>
    have ⟨one,two,three,four⟩:=mixed_turns hm
    intro u v h
    simp [orbit] at h;rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    exact one;exact two;exact three;exact four

def fPrev (m t b:Nat) := if b=0 then m-1 else if b=m-(t+1) then 0 else b-1
def bPrev (m t b:Nat) := if b=0 then stop m else if b=stop m ∧ m+t<b then m+t else b-1
def uPrev (m b:Nat) := if b=stop m then m-1 else b-1

private theorem f_inverse {m t a:Nat} (ht:t+3≤m) (h:fActive m (t+1) a) :
    fPrev m t (fNext m t a)=a ∧ fNext m t (fPrev m t a)=a ∧ fActive m (t+1) (fPrev m t a) := by
  unfold fPrev fNext fActive at *;(repeat' split) <;> omega
private theorem b_inverse {m t a:Nat} (hm:4≤m) (ht:t+3≤m) (h:bActive m (t+1) a) :
    bPrev m t (bNext m t a)=a ∧ bNext m t (bPrev m t a)=a ∧ bActive m (t+1) (bPrev m t a) := by
  have up:m+t≤stop m:=by unfold stop;omega
  have pos:=stop_range hm
  unfold bPrev bNext bActive at *;(repeat' split) <;> omega

def owner (m:Nat) (w:Wire) : Sector :=
  match w.band,w.rising with
  | .forward t,true=>.forward t w.site
  | .forward t,false=>.forward t (fPrev m t w.site)
  | .lower,true=>if w.site+1<m then .lower w.site else .mixed
  | .lower,false=>if w.site=0 then .mixed else .lower (w.site-1)
  | .upper,true=>if w.site=stop m then .mixed else .upper w.site
  | .upper,false=>if w.site=0 then .mixed else .upper (uPrev m w.site)
  | .backward t,true=>.backward t w.site
  | .backward t,false=>.backward t (bPrev m t w.site)

theorem recover_sector (m:Nat) (hm:4≤m) (f:Sector) (ok:validSector m f) (w:Wire) (inFace:w∈orbit m f) :
    owner m w=f := by
  have sp:=stop_range hm
  cases f with
  | forward t a=>
    simp [orbit,pair] at inFace;rcases inFace with rfl|rfl
    · rfl
    · exact congrArg (Sector.forward t) (f_inverse ok.1 ok.2).1
  | backward t a=>
    simp [orbit,pair] at inFace;rcases inFace with rfl|rfl
    · rfl
    · exact congrArg (Sector.backward t) (b_inverse hm ok.1 ok.2).1
  | lower a=>
    change a+1<m at ok
    simp [orbit,pair] at inFace;rcases inFace with rfl|rfl <;> simp [owner,rightSite,ok]
  | upper a=>
    change a<m at ok
    simp [orbit,pair] at inFace;rcases inFace with rfl|rfl <;>
      simp (disch:=omega) [owner,rightSite,upEnd,uPrev,if_pos,if_neg] <;> (repeat' split) <;> congr 1 <;> omega
  | mixed=>
    simp [orbit] at inFace;rcases inFace with rfl|rfl|rfl|rfl <;>
      simp (disch:=omega) [owner,if_pos,if_neg]

theorem every_internal_wire (m:Nat) (hm:4≤m) (w:Wire) (ok:validWire m w) :
    validSector m (owner m w) ∧ w∈orbit m (owner m w) := by
  have sp:=stop_range hm
  obtain ⟨b,a,r⟩:=w
  cases b with
  | forward t=>
    obtain ⟨ht,ha⟩:=ok
    cases r with
    | true=>exact ⟨⟨ht,ha⟩,by simp [owner,orbit,pair]⟩
    | false=>have h:=f_inverse ht ha;exact ⟨⟨ht,h.2.2⟩,by simp [owner,orbit,pair,rightSite,h.2.1]⟩
  | backward t=>
    obtain ⟨ht,ha⟩:=ok
    cases r with
    | true=>exact ⟨⟨ht,ha⟩,by simp [owner,orbit,pair]⟩
    | false=>have h:=b_inverse hm ht ha;exact ⟨⟨ht,h.2.2⟩,by simp [owner,orbit,pair,rightSite,h.2.1]⟩
  | lower=>
    change a<m at ok;cases r <;> simp [owner] <;> (repeat' split) <;> simp [validSector,orbit,pair,rightSite] <;> omega
  | upper=>
    change a<m ∨ a=stop m at ok;cases r <;> simp [owner] <;> (repeat' split) <;>
      simp [validSector,orbit,pair,rightSite,upEnd,uPrev] <;> (repeat' split) <;> omega

/-- Every bridge of the transfer diagram is on exactly one of the listed
face walks in its specified orientation. -/
theorem unique_face_at_wire {m:Nat} (hm:4≤m) (w:Wire) (ok:validWire m w) :
    ∃f,validSector m f ∧ closedSteps m (orbit m f) ∧ w∈orbit m f ∧
      ∀g,validSector m g → w∈orbit m g → g=f := by
  obtain ⟨v,included⟩:=every_internal_wire m hm w ok
  exact ⟨owner m w,v,orbit_is_face m hm _ v,included,fun g z t=>(recover_sector m hm g z w t).symm⟩

end MuThree.Annular.Faces
