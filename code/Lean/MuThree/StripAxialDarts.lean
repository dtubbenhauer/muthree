import MuThree.StripSixPanels

/-! Ordered physical darts of the two sheets of the axial web. A dart
names its two endpoints and its sheet. The exterior legs meet their
reflections. The numerically ordered cut ports carry these same physical
names on the two sides of every join. -/
set_option Elab.async false
namespace MuThree.StripAxial
open MuThree.Double.Diagram
open MuThree.StripSix (options all_options graph ports)

structure Address where
  origin : P
  target : P
  free : Bool
  sheet : Bool
  deriving Repr, DecidableEq, Inhabited

def shiftPoint (u : Int) (p : P) : P := (p.1+18*u,p.2)
def shift (u : Int) (a : Address) : Address :=
  ⟨shiftPoint u a.origin,shiftPoint u a.target,a.free,a.sheet⟩
def opposite (a : Address) : Address :=
  if a.free then {a with sheet:=!a.sheet} else ⟨a.target,a.origin,false,a.sheet⟩

theorem opposite_invol (a : Address) : opposite (opposite a)=a := by
  obtain ⟨p,q,f,s⟩:=a;cases f <;> cases s <;> rfl

theorem opposite_shift (u : Int) (a : Address) : opposite (shift u a)=shift u (opposite a) := by
  obtain ⟨p,q,f,s⟩:=a;cases f <;> rfl

theorem shift_shift (u t : Int) (a : Address) : shift u (shift t a)=shift (u+t) a := by
  obtain ⟨⟨px,py⟩,⟨qx,qy⟩,f,s⟩:=a
  simp only [shift,shiftPoint,Address.mk.injEq,Prod.mk.injEq,true_and,and_true];omega
theorem shift_inj (u : Int) {a b : Address} (h:shift u a=shift u b) : a=b := by
  obtain ⟨⟨px,py⟩,⟨qx,qy⟩,f,s⟩:=a;obtain ⟨⟨rx,ry⟩,⟨tx,ty⟩,e,g⟩:=b
  simp [shift,shiftPoint] at h; simp [h]

structure Frame where
  west : Nat
  east : Nat
  graph : Graph
  names : Array Address
abbrev Frame.bound (a : Frame) := a.west+a.east
def Frame.name (a : Frame) (i : Nat) := a.names[i]!
def Frame.other (a : Frame) (i : Nat) := mate a.graph i

def frame (c : Chart) : Frame := Id.run do
  let g:=graph c
  let w:=ports c.west
  let e:=ports c.east
  let n:=w+e
  let vtx:=(stars c).getD [] |>.toArray
  let raw:=Array.ofFn (n:=g.size) fun (j:Fin g.size)=>
    let i:=j.val-n
    let m:=i%6
    let side:=m≥3
    let v:=vtx[i/6]!
    let ray:=v.rays[if side then 5-m else m]!
    (⟨v.atPoint,ray.target,ray.free,decide side⟩:Address)
  let names:=Array.ofFn (n:=g.size) fun (j:Fin g.size)=>
    if j.val<n then
      let a:=raw[mate g j]!
      if j.val<w then a else opposite a
    else raw[j.val]!
  return ⟨w,e,g,names⟩

def Incidence (c : Chart) (f : Frame) (i : Fin f.graph.size) :=
  let j:=f.other i
  j<f.graph.size ∧ f.other j=i.val ∧
  (i.val<f.bound → f.bound≤j) ∧
  (if i.val<f.west ∨ j<f.west then f.name i=f.name j else opposite (f.name i)=f.name j) ∧
  (f.bound≤i.val → inSlab c (f.name i).origin=true ∧ f.bound≤rot f.bound i ∧ rot f.bound i<f.graph.size)
instance (c : Chart) (f : Frame) (i : Fin f.graph.size) : Decidable (Incidence c f i) := by
  unfold Incidence;infer_instance

def LocalFacts (c : Chart) (f : Frame) :=
  f.bound≤f.graph.size ∧ (∀i:Fin f.graph.size, Incidence c f i) ∧
  (∀i j:Fin f.graph.size, f.bound≤i.val → f.bound≤j.val → f.name i=f.name j → i=j)
instance (c : Chart) (f : Frame) : Decidable (LocalFacts c f) := by unfold LocalFacts;infer_instance

def twoNames (x y : Frame) := ∀j:Fin 6, x.name (x.west+j)=shift 1 (y.name j)
instance (x y : Frame) : Decidable (twoNames x y) := by unfold twoNames;infer_instance

set_option maxRecDepth 100000 in
private theorem checks :
    options.all (fun w=>options.all (fun e=>decide (LocalFacts ⟨w,e⟩ (frame ⟨w,e⟩))))=true ∧
    options.all (fun w=>[false,true].all (fun b=>options.all (fun e=>decide (twoNames (frame ⟨w,some b⟩) (frame ⟨some b,e⟩)))))=true := by
  native_decide

theorem frame_facts (c : Chart) : LocalFacts c (frame c) := by
  obtain ⟨w,e⟩:=c
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checks.1 w (all_options w)) e (all_options e))
theorem seam_names (w e:Option Bool) (b:Bool) : twoNames (frame ⟨w,some b⟩) (frame ⟨some b,e⟩) := by
  have atW:=List.all_eq_true.mp checks.2 w (all_options w)
  have atB:=List.all_eq_true.mp atW b (by cases b <;> simp)
  exact of_decide_eq_true (List.all_eq_true.mp atB e (all_options e))

end MuThree.StripAxial
