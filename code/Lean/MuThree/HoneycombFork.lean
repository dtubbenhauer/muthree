import MuThree.HoneycombColoringFiber

/-! The all-positive boundary in Theorem 1E.1. The edge cut at a
perimeter triangle is the side joining its two unchosen dual centers.
The new fork vertex retains that edge and adds two ends. Fix one of
its two periodic extensions; the fixed-exterior fiber is unchanged. -/
namespace MuThree.Honeycomb.Patches
open MuThree.Honeycomb

def sides (_ : Bool) (i : Fin 3) : Fin 3 :=
  if i=0 then 2 else if i=1 then 1 else 0

private theorem edge_opposite : ∀ b (i : Fin 3),
    let t : Tri := ⟨b,0,0⟩
    let e := endpoints (slot t (sides b i))
    ∀ k : Fin 3, k≠i ↔ e.1=Disk.centers (triVertex t) k ∨ e.2=Disk.centers (triVertex t) k := by native_decide

private theorem centers_move (c : Axial) (t : Tri) (i : Fin 3) :
    Disk.centers (triVertex (move c t)) i=add c (Disk.centers (triVertex t) i) := by
  have cases3 : i=0 ∨ i=1 ∨ i=2 := by revert i;decide
  rcases t with ⟨d,x,y⟩
  cases d <;> rcases cases3 with rfl|rfl|rfl <;> simp [Disk.centers,triVertex,move,add] <;> omega
private theorem ends_move (c : Axial) (e : Edge) :
    endpoints (shift c e)=(add c (endpoints e).1,add c (endpoints e).2) := by
  unfold endpoints shift add
  split <;> simp_all [Int.add_assoc] <;> split <;> simp_all

private theorem opposite_ends (t : Tri) (i : Fin 3) :
    (∃j : Fin 3,j≠i ∧ (endpoints (slot t (sides t.down i))).1=Disk.centers (triVertex t) j) ∧
    (∃j : Fin 3,j≠i ∧ (endpoints (slot t (sides t.down i))).2=Disk.centers (triVertex t) j) := by
  have atZero : ∀ b (i : Fin 3),
    let t : Tri := ⟨b,0,0⟩
    (∃j : Fin 3,j≠i ∧ (endpoints (slot t (sides t.down i))).1=Disk.centers (triVertex t) j) ∧
    (∃j : Fin 3,j≠i ∧ (endpoints (slot t (sides t.down i))).2=Disk.centers (triVertex t) j) := by native_decide
  rcases t with ⟨b,x,y⟩
  have eqn : Tri.mk b x y=move (x,y) ⟨b,0,0⟩ := by simp [move]
  obtain ⟨⟨j,jn,jh⟩,⟨k,kn,kh⟩⟩ := atZero b i
  refine ⟨⟨j,jn,?_⟩,⟨k,kn,?_⟩⟩ <;> rw [eqn,move_slot,ends_move,centers_move]
  · exact congrArg (add (x,y)) jh
  · exact congrArg (add (x,y)) kh

abbrev NegativePort (L : Nat) := Fin 3 × Fin (L+1)
def negTri (L : Nat) (p : NegativePort L) : Tri :=
  let x := Disk.leg L true p.1 p.2
  ⟨x.down,x.u,x.v⟩

def legEdge (L : Nat) (p : NegativePort L) : Edge := slot (negTri L p) (sides (negTri L p).down p.1)

private theorem unique_center (L : Nat) (p : NegativePort L) :
    ∀j,Disk.incident L (triVertex (negTri L p)) j → j=p.1 := by
  have here := Disk.port L true p.1 p.2
  have fixed : Disk.incident L (triVertex (negTri L p)) p.1 := by
    change Disk.incident L (Disk.mirror (Disk.upperLeg L p.1 p.2)) p.1
    rw [Disk.reflected]
    exact (Disk.upper_param L p.1 p.2).1
  obtain ⟨i,_,uniq⟩ := here
  intro j hit
  exact (uniq j hit).trans (uniq _ fixed).symm

theorem outside (L : Nat) (p : NegativePort L) :
    ¬inDisk L (endpoints (legEdge L p)).1 ∧ ¬inDisk L (endpoints (legEdge L p)).2 := by
  obtain ⟨⟨i,ne,eqn⟩,⟨j,ne',eqn'⟩⟩ := opposite_ends (negTri L p) p.1
  constructor
  · intro h
    apply ne (unique_center L p i ?_)
    change inDisk L (endpoints (slot _ _)).1 at h
    rw [eqn] at h
    exact h
  · intro h
    apply ne' (unique_center L p j ?_)
    change inDisk L (endpoints (slot _ _)).2 at h
    rw [eqn'] at h
    exact h

theorem patch_site_inner (L : Nat) (g : Hex L) (s : Site) : inDisk L (endpoints (placed g s)).1 := by
  have offsets : ∀ i : Fin 6, ∀ j : Fin 5,inDisk 2 (endpoints (site (i,j))).1 := by unfold inDisk; native_decide
  have bound : inDisk 2 (endpoints (site s)).1 := offsets s.1 s.2
  obtain ⟨large,centered⟩ := g.property
  unfold placed
  rw [ends_move]
  simp only [inDisk,origin,hexSites,add] at *
  omega

theorem fork_external (L : Nat) (p : NegativePort L) : ¬Inside (Hex L) (legEdge L p) := by
  rintro ⟨⟨g,s⟩,eqn⟩
  exact (outside L p).1 (eqn ▸ patch_site_inner L g s)

def branch (c : Color) : Color × Color := (c+1,c+2)
def ForkFiber (L : Nat) :=
  {p : Fiber (Hex L) L × (NegativePort L → Color × Color) //
    ∀i, p.2 i=branch (periodic (legEdge L i)) ∧ distinct3 (p.1.val (legEdge L i)) (p.2 i).1 (p.2 i).2=true}

def fork (L : Nat) (f : Fiber (Hex L) L) : ForkFiber L :=
  ⟨(f,fun i => branch (periodic (legEdge L i))),fun i => ⟨rfl,by
    rw [f.property.2 _ (fork_external L i)]
    have distinct : ∀c : Color, distinct3 c (branch c).1 (branch c).2=true := by decide
    exact distinct _⟩⟩

def forgetFork {L : Nat} (p : ForkFiber L) := p.val.1

theorem fork_forget (L : Nat) (p : ForkFiber L) : fork L (forgetFork p)=p := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact funext (fun i => (p.property i).1.symm)

theorem fork_coloring_fiber (L : Nat) :
    (∀ f : Fiber (Hex L) L, forgetFork (fork L f)=f) ∧
    (∀ f : ForkFiber L, fork L (forgetFork f)=f) := ⟨fun _ => rfl,fork_forget L⟩
/-- All colorings at the chosen outer boundary. Edges beyond the cropped
drawing are assigned the periodic values to make this a function on the
lattice without introducing extra states. -/
def Global (L : Nat) := {f : Edge → Color // (∀t, OnDisk L t → legal f t) ∧
  ∀e, (¬used L e ∨ (¬inDisk L (endpoints e).1 ∧ ¬inDisk L (endpoints e).2)) → f e=periodic e}

theorem hex_edge_used (L : Nat) (g : Hex L) (s : Site) : used L (placed g s) := by
  obtain ⟨v,e⟩ := incident_corners s false
  refine ⟨placedCorner g v,(site s).dir,hex_on_disk L g v,?_⟩
  change slot (move _ _) _=_
  rw [move_slot,←e]
  have step : slot (attached (site s) false) (site s).dir=site s := by
    cases hs : site s with | mk _ _ _ => simp [attached,slot]
  rw [step]; rfl

def globalize (L : Nat) (p : Fiber (Hex L) L) : Global L :=
  ⟨p.val,p.property.1,fun e h => p.property.2 e (by
    rintro ⟨⟨g,s⟩,rfl⟩
    rcases h with h|h
    · exact h (hex_edge_used L g s)
    · exact h.1 (patch_site_inner L g s))⟩

def GlobalFork (L : Nat) := {p : Global L × (NegativePort L → Color×Color) //
  ∀i, p.2 i=branch (periodic (legEdge L i)) ∧ distinct3 (p.1.val (legEdge L i)) (p.2 i).1 (p.2 i).2=true}

def globalizeFork (L : Nat) (p : ForkFiber L) : GlobalFork L :=
  ⟨(globalize L p.val.1,p.val.2),p.property⟩

end MuThree.Honeycomb.Patches
