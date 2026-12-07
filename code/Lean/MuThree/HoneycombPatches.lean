import MuThree.HoneycombPacking

/-! Physical extension of the fixed periodic exterior (§5A). A lattice edge
is numbered by its orientation and unit square. A primal vertex is one of
the two triangles of that square in the dual lattice. -/
namespace MuThree.Honeycomb.Patches
open MuThree.Honeycomb

private instance prodAll {A B : Type} (P : A×B → Prop)
    [Decidable (∀ a b, P (a,b))] : Decidable (∀ x, P x) :=
  decidable_of_iff (∀ a b, P (a,b)) ⟨fun h x => h x.1 x.2, fun h a b => h (a,b)⟩
private instance prodEx {A B : Type} (P : A×B → Prop)
    [Decidable (∃ a b, P (a,b))] : Decidable (∃ x, P x) :=
  decidable_of_iff (∃ a b, P (a,b)) ⟨fun ⟨a,b,h⟩ => ⟨(a,b),h⟩, fun ⟨x,h⟩ => ⟨x.1,x.2,h⟩⟩

abbrev Site := Fin 6 × Fin 5
abbrev Corner := Fin 6 × Fin 4
abbrev Terminal := Fin 6 × Bool
abbrev Port := Sum Site Terminal
structure Edge where
  dir : Fin 3
  x : Int
  y : Int
  deriving DecidableEq, Repr
structure Tri where
  down : Bool
  x : Int
  y : Int
  deriving DecidableEq, Repr

def shift (c : Axial) (e : Edge) : Edge := ⟨e.dir,c.1+e.x,c.2+e.y⟩
def move (c : Axial) (t : Tri) : Tri := ⟨t.down,c.1+t.x,c.2+t.y⟩
def slot (t : Tri) (d : Fin 3) : Edge :=
  ⟨d,t.x+(if t.down && d==1 then 1 else 0),t.y+(if t.down && d==0 then 1 else 0)⟩
def attached (e : Edge) (down : Bool) : Tri :=
  ⟨down,e.x-(if down && e.dir==1 then 1 else 0),e.y-(if down && e.dir==0 then 1 else 0)⟩

theorem move_slot (c : Axial) (t : Tri) (d : Fin 3) : slot (move c t) d=shift c (slot t d) := by
  simp [move,slot,shift,Int.add_assoc]
theorem attached_slot (t : Tri) (d : Fin 3) : attached (slot t d) t.down=t := by
  rcases t with ⟨b,x,y⟩
  simp [attached,slot]
theorem attached_shift (c : Axial) (e : Edge) (b : Bool) :
    attached (shift c e) b=move c (attached e b) := by simp [attached,move,shift]; omega

def add (a b : Axial) : Axial := (a.1+b.1,a.2+b.2)
def delta (i : Fin 6) := neighbor (0,0) i
def between (a b : Axial) : Edge :=
  ⟨if a.2=b.2 then 0 else if a.1=b.1 then 1 else 2,min a.1 b.1,min a.2 b.2⟩
def endpoints (e : Edge) : Axial × Axial :=
  if e.dir=0 then ((e.x,e.y),(e.x+1,e.y))
  else if e.dir=1 then ((e.x,e.y),(e.x,e.y+1))
  else ((e.x+1,e.y),(e.x,e.y+1))

def site (s : Site) : Edge :=
  let d := delta s.1
  let a := delta (prevSide s.1)
  let b := delta (s.1+1)
  if s.2=0 then between (0,0) d
  else if s.2=1 then between a d
  else if s.2=2 then between d (add d a)
  else if s.2=3 then between d (add d d)
  else between d (add d b)
def terminal (s : Terminal) : Edge :=
  let d := delta s.1
  let a := delta (if s.2 then s.1+1 else prevSide s.1)
  between (add d a) (add d d)
def fromThree (a b c : Axial) : Tri :=
  let x := min a.1 (min b.1 c.1)
  let y := min a.2 (min b.2 c.2)
  ⟨decide ((x,y)≠a ∧ (x,y)≠b ∧ (x,y)≠c),x,y⟩
def corner (v : Corner) : Tri :=
  let d := delta v.1
  let a := delta (prevSide v.1)
  let b := delta (v.1+1)
  if v.2=0 then fromThree (0,0) a d
  else if v.2=1 then fromThree a d (add a d)
  else if v.2=2 then fromThree d (add d a) (add d d)
  else fromThree d (add d d) (add d b)

def entry (v : Corner) (k : Fin 3) : Port :=
  let i := v.1
  let a := prevSide i
  if v.2=0 then .inl (if k=0 then (a,0) else if k=1 then (i,0) else (i,1))
  else if v.2=1 then .inl (if k=0 then (a,4) else if k=1 then (i,2) else (i,1))
  else if k=2 then .inr (i,decide (v.2=3))
  else if v.2=2 then .inl (i,if k=0 then 2 else 3)
  else .inl (i,if k=0 then 3 else 4)
def portEdge : Port → Edge := Sum.elim site terminal

theorem incidence :
    (∀ v k, slot (corner v) (portEdge (entry v k)).dir=portEdge (entry v k)) ∧
    (∀ v k l, (portEdge (entry v k)).dir=(portEdge (entry v l)).dir → k=l) := by native_decide

theorem all_directions : ∀ (v : Corner) (d : Fin 3), ∃ k, (portEdge (entry v k)).dir=d := by native_decide
theorem incident_corners : ∀ s b, ∃ v, attached (site s) b=corner v := by native_decide
theorem site_injective : ∀ a b, site a=site b → a=b := by native_decide
theorem terminal_external : ∀ p s, terminal p ≠ site s := by native_decide
theorem corner_box : ∀ v, -2≤(corner v).x ∧ (corner v).x≤1 ∧ -2≤(corner v).y ∧ (corner v).y≤1 := by native_decide
theorem site_box : ∀ v, -2≤(site v).x ∧ (site v).x≤1 ∧ -2≤(site v).y ∧ (site v).y≤1 := by native_decide

def periodic (e : Edge) : Color := edgeColor (endpoints e).1 (endpoints e).2

private theorem move_face (c x : Axial) : faceColor (add c x)=faceColor c+faceColor x := by
  apply Fin.ext
  change (((c.1+x.1)+2*(c.2+x.2))%3).toNat=(((c.1+2*c.2)%3).toNat+((x.1+2*x.2)%3).toNat)%3
  omega
private theorem moved_ends (c : Axial) (e : Edge) :
    endpoints (shift c e)=(add c (endpoints e).1,add c (endpoints e).2) := by
  unfold endpoints shift add
  split <;> simp_all [Int.add_assoc] <;> split <;> simp_all
theorem translated_periodic (c : Axial) (e : Edge)
    (different : faceColor (endpoints e).1 ≠ faceColor (endpoints e).2) :
    periodic (shift c e)=faceColor c+periodic e := by
  have rel : ∀ a b d : Color, b≠d → missing (a+b) (a+d)=a+missing b d := by decide
  simp only [periodic,moved_ends,edgeColor,move_face]
  exact rel _ _ _ different

theorem periodic_term : ∀ p, periodic (terminal p)=legColor p.1 ∧
    faceColor (endpoints (terminal p)).1 ≠ faceColor (endpoints (terminal p)).2 := by native_decide

def legal (f : Edge → Color) (t : Tri) := ∀ i j : Fin 3, i≠j → f (slot t i)≠f (slot t j)

theorem periodic_legal (t : Tri) : legal periodic t := by
  have finite_check : ∀ (b : Bool) (i j : Fin 3), i≠j →
      periodic (slot ⟨b,0,0⟩ i) ≠ periodic (slot ⟨b,0,0⟩ j) := by native_decide
  have different : ∀ (b : Bool) (i : Fin 3),
      faceColor (endpoints (slot ⟨b,0,0⟩ i)).1≠faceColor (endpoints (slot ⟨b,0,0⟩ i)).2 := by native_decide
  have cancel : ∀ a b d : Color, b≠d → a+b≠a+d := by decide
  rcases t with ⟨b,x,y⟩
  have eqn : Tri.mk b x y=move (x,y) ⟨b,0,0⟩ := by simp [move]
  intro i j h
  rw [eqn,move_slot,move_slot,translated_periodic _ _ (different b i),translated_periodic _ _ (different b j)]
  exact cancel _ _ _ (finite_check _ _ _ h)

end MuThree.Honeycomb.Patches
