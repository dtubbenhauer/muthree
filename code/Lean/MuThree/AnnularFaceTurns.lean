import MuThree.AnnularFaceCensus

/-! The E,N,W,S rotation at the angular attachment points. The regular
horizontal rail can be subdivided at every key without changing any
face degree. The partial rail stops at 0 and the pause station. -/
set_option Elab.async false
namespace MuThree.Annular.Faces
open Leg

inductive RowKind | forward (t:Nat) | partialPath | backward (t:Nat) deriving DecidableEq,Repr,Inhabited
inductive BandKind | forward (t:Nat) | lower | upper | backward (t:Nat) deriving DecidableEq,Repr,Inhabited

def goForward : RowKind→Bool | .backward _=>false | _=>true
def activeAt (m:Nat) : RowKind→Leg→Nat→Bool
  | .forward t,inward,i=>decide (fActive m t i)
  | .forward t,outward,i=>decide (fActive m (t+1) i)
  | .partialPath,inward,i=>decide (i<m)
  | .partialPath,outward,i=>decide (i<m ∨ i=stop m)
  | .backward t,inward,i=>decide (bActive m t i)
  | .backward t,outward,i=>decide (bActive m (t+1) i)

def genuine (m:Nat) (r:RowKind) (i:Nat) (s:Leg) :=
  activeAt m r s i && !(r==.partialPath && s==outward && (decide (i=0) || decide (i=stop m)))

private theorem key_props (fw:Bool) (i:Nat) (s:Leg) :
    2*i≤key fw i s ∧ key fw i s≤2*i+1 ∧ key fw i inward≠key fw i outward := by
  cases fw <;> cases s <;> by_cases z:i=0 <;> simp [key,z]

theorem key_injective {fw:Bool} {p q:Node} (h:key fw p.1 p.2=key fw q.1 q.2) : p=q := by
  obtain ⟨i,a⟩:=p;obtain ⟨j,b⟩:=q
  have l:=key_props fw i a;have r:=key_props fw j b
  change key fw i a=key fw j b at h
  have same:i=j:=by omega
  subst j;cases a <;> cases b <;> simp_all

theorem same_leg_arc (fw:Bool) (s:Leg) {a b:Nat} (ne:a≠b) (i:Nat) :
    railBetween fw s a b s i ↔ between a b i := by
  have a':=key_props fw a s;have b':=key_props fw b s;have i':=key_props fw i s
  unfold railBetween between
  by_cases u:i=a <;> by_cases v:i=b <;> simp_all <;> (repeat' split) <;> omega

def fromKey (r:RowKind) (n:Node) := key (goForward r) n.1 n.2

/-- The actual cyclic order is east, north, west, south. Travel to the
next available dart in that order from the reversed incident dart. -/
inductive Direction | east | north | west | south deriving Repr,DecidableEq,Inhabited
open Direction
def nextCCW : Direction→Direction | east=>north | north=>west | west=>south | south=>east
def turn (present:Direction→Bool) (cameFrom:Direction) :=
  let a:=nextCCW cameFrom
  let b:=nextCCW a
  let c:=nextCCW b
  if present a then a else if present b then b else if present c then c else cameFrom

def portDirections (m:Nat) (r:RowKind) (p:Node) : Direction→Bool
  | east=>r != .partialPath || decide (fromKey r p<key true (stop m) outward)
  | west=>r != .partialPath || decide (0<fromKey r p)
  | south=>p.2==inward && activeAt m r inward p.1
  | north=>p.2==outward && activeAt m r outward p.1

def intoRail (m:Nat) (r:RowKind) (p:Node) := turn (portDirections m r p) (if p.2=inward then south else north)
def approach (eastward:Bool) := if eastward then west else east
def along (eastward:Bool) := if eastward then east else west

/-- The only redirection on entering on a radial bridge is at the
bivalent initial end of the partial path. -/
def startsEast (r:RowKind) (p:Node) := p.2==inward || (r==.partialPath && decide (p.1=0))
def blocker (m:Nat) (r:RowKind) (eastward:Bool) (p:Node) :=
  activeAt m r p.2 p.1 &&
    (if eastward then p.2==inward || (r==.partialPath && decide (p.1=stop m)) else p.2==outward)

private theorem partial_keys (m i:Nat) (hm:4≤m) (r:Leg) (on:activeAt m .partialPath r i=true) :
    key true i r≤key true (stop m) outward ∧
    (key true i r=0 ↔ i=0 ∧ r=outward) ∧
    (key true i r=key true (stop m) outward ↔ i=stop m ∧ r=outward) := by
  have s:=stop_range hm
  have pn:stop m≠0:=by omega
  cases r <;> by_cases z:i=0 <;> by_cases w:i=stop m <;>
    simp (disch:=omega) [activeAt,key,z,w,pn,if_pos,if_neg] at on ⊢ <;> omega

theorem radial_start (m:Nat) (hm:4≤m) (r:RowKind) (p:Node) (on:activeAt m r p.2 p.1=true) :
    intoRail m r p=along (startsEast r p) := by
  obtain ⟨i,s⟩:=p
  cases r with
  | forward t=>cases s <;> rfl
  | backward t=>cases s <;> rfl
  | partialPath=>
    have ⟨le,z,q⟩:=partial_keys m i hm s on
    have sp:=stop_range hm
    have zeroP:0≠stop m:=by omega
    cases s <;> by_cases v:i=0 <;> by_cases x:i=stop m <;>
      simp (disch:=omega) [intoRail,portDirections,turn,nextCCW,fromKey,goForward,startsEast,
        along,activeAt,v,x,zeroP,if_pos,if_neg] at * <;> omega

/-- Local face successor when following a horizontal side. Optional
oppositely directed branches cause no turn in that face. At the far
end of the partial path the successor necessarily ascends. -/
theorem horizontal_turn (m:Nat) (hm:4≤m) (r:RowKind) (p:Node) (e:Bool)
    (on:activeAt m r p.2 p.1=true) :
    turn (portDirections m r p) (approach e)=
      (if blocker m r e p then (if p.2=inward then south else north) else along e) := by
  obtain ⟨i,s⟩:=p
  cases r with
  | forward t=>cases s <;> cases e <;> simp_all [blocker,turn,portDirections,nextCCW,approach,along]
  | backward t=>cases s <;> cases e <;> simp_all [blocker,turn,portDirections,nextCCW,approach,along]
  | partialPath=>
    have ⟨le,z,q⟩:=partial_keys m i hm s on
    have h:=stop_range hm
    cases s <;> cases e <;> by_cases v:i=0 <;> by_cases x:i=stop m <;>
      simp (disch:=omega) [blocker,turn,portDirections,nextCCW,approach,along,fromKey,goForward,
        activeAt,v,x,if_pos,if_neg] at * <;> omega

/-- Along a rail from p to q the full list of turns consists of the
occupied attachment points strictly between their integer keys. -/
def crosses (r:RowKind) (e:Bool) (p q x:Node) :=
  if e then between (fromKey r p) (fromKey r q) (fromKey r x)
  else between (fromKey r q) (fromKey r p) (fromKey r x)

/-- Certificate of the *first* radial dart reached by the local rotation
on the receiving rail. On the partial rail the traversed interval stays
within the actual open path. -/
structure Transit (m:Nat) (r:RowKind) (p q:Node) : Prop where
  start : activeAt m r p.2 p.1=true
  finish : blocker m r (startsEast r p) q=true
  distinct : p≠q
  inside : r=.partialPath →
    if startsEast r p then fromKey r p<fromKey r q else fromKey r q<fromKey r p
  no_earlier : ∀x:Node,crosses r (startsEast r p) p q x → blocker m r (startsEast r p) x=false

private theorem separateKeys (a b c:Nat) (ab:a≠b) (ac:a≠c) (bc:b≠c) : between a b c ∨ between a c b := by
  unfold between;(repeat' split) <;> omega

theorem transit_unique {m r p q z} (h:Transit m r p q) (k:Transit m r p z) : q=z := by
  apply Classical.byContradiction;intro ne
  have injective {a b:Node} (e:a≠b) : fromKey r a≠fromKey r b:=fun v=>e (key_injective v)
  have aq:=injective h.distinct;have az:=injective k.distinct;have qz:=injective ne
  cases e:startsEast r p with
  | true=>
    rcases separateKeys _ _ _ aq az qz with a|b
    · have wrong:=h.no_earlier z (by simpa [crosses,e] using a)
      rw [k.finish] at wrong;contradiction
    · have wrong:=k.no_earlier q (by simpa [crosses,e] using b)
      rw [h.finish] at wrong;contradiction
  | false=>
    have cases' : between (fromKey r q) (fromKey r p) (fromKey r z) ∨
        between (fromKey r z) (fromKey r p) (fromKey r q) := by unfold between;(repeat' split) <;> omega
    rcases cases' with a|b
    · have wrong:=h.no_earlier z (by simpa [crosses,e] using a)
      rw [k.finish] at wrong;contradiction
    · have wrong:=k.no_earlier q (by simpa [crosses,e] using b)
      rw [h.finish] at wrong;contradiction

end MuThree.Annular.Faces
