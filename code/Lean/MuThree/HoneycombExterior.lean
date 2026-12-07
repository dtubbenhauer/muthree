import MuThree.HoneycombPatches

namespace MuThree.Honeycomb.Patches
open MuThree.Honeycomb

abbrev Grid (r : Nat) := Fin (r+1) × Fin (r+1)
class Positioned (I : Type) where
  ij : I → Axial
  distinguish : ∀ {a b}, ij a=ij b → a=b

instance squareSites (r : Nat) : Positioned (Grid r) where
  ij p := (p.1.val,p.2.val)
  distinguish {a b} h := by
    apply Prod.ext <;> apply Fin.ext
    · have he : (a.1.val:Int) = b.1.val := congrArg Prod.fst h; omega
    · have he : (a.2.val:Int) = b.2.val := congrArg Prod.snd h; omega

def origin {I : Type} [Positioned I] (g : I) : Axial :=
  (4*(Positioned.ij g).1,4*(Positioned.ij g).2)
def placed {I : Type} [Positioned I] (g : I) (s : Site) := shift (origin g) (site s)
def placedCorner {I : Type} [Positioned I] (g : I) (v : Corner) := move (origin g) (corner v)

private theorem grid_of_eq {I : Type} [Positioned I] (a b : I) {x y z t : Int}
    (hx : -2≤x ∧ x≤1) (hy : -2≤y ∧ y≤1) (hz : -2≤z ∧ z≤1) (ht : -2≤t ∧ t≤1)
    (h : (origin a).1+x=(origin b).1+z) (h' : (origin a).2+y=(origin b).2+t) : a=b := by
  simp [origin] at h h'
  apply Positioned.distinguish
  apply Prod.ext <;> omega

theorem placed_unique {I : Type} [Positioned I] {a b : I} {s t : Site} (h : placed a s=placed b t) : a=b ∧ s=t := by
  have s' := site_box s
  have t' := site_box t
  have ab := grid_of_eq a b ⟨s'.1,s'.2.1⟩ s'.2.2 ⟨t'.1,t'.2.1⟩ t'.2.2
    (congrArg Edge.x h) (congrArg Edge.y h)
  subst b
  refine ⟨rfl,site_injective s t ?_⟩
  have wd := congrArg Edge.dir h
  have wx := congrArg Edge.x h
  have wy := congrArg Edge.y h
  cases hs : site s with | mk d x y =>
    cases ht : site t with | mk e u v =>
      simp only [placed,hs,ht,shift,Int.add_right_inj] at wd wx wy
      simp_all

theorem corners_separate {I : Type} [Positioned I] {a b : I} {s t : Corner}
    (h : placedCorner a s=placedCorner b t) : a=b := by
  have s' := corner_box s
  have t' := corner_box t
  exact grid_of_eq a b ⟨s'.1,s'.2.1⟩ s'.2.2 ⟨t'.1,t'.2.1⟩ t'.2.2
    (congrArg Tri.x h) (congrArg Tri.y h)

theorem touches_corner {I : Type} [Positioned I] (t : Tri) (d : Fin 3) (a : I) (s : Site) (h : slot t d=placed a s) :
    ∃ v, t=placedCorner a v := by
  obtain ⟨v,eqn⟩ := incident_corners s t.down
  refine ⟨v,?_⟩
  calc t=attached (slot t d) t.down := (attached_slot ..).symm
       _=attached (shift (origin a) (site s)) t.down := by rw [h]; rfl
       _=placedCorner a v := by rw [attached_shift,eqn]; rfl

def readSite (p : Fin 6 → Petal) (s : Site) : Color :=
  let x := p s.1
  if s.2=0 then x.inner else if s.2=1 then x.spoke else if s.2=2 then x.first else if s.2=3 then x.middle else x.last
def readPort (p : Fin 6 → Petal) : Port → Color := Sum.elim (readSite p) (fun s => legColor s.1)
def readTriple (p : Fin 6 → Petal) (v : Corner) (j : Fin 3) := readPort p (entry v j)

private theorem four (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by revert i; decide
private theorem three (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by revert i; decide
theorem legal_corners (p : Fin 6 → Petal) :
    AllVerticesFit p ↔ ∀ v i j, i≠j → readTriple p v i≠readTriple p v j := by
  have one (v : Corner) : (∀ i j, i≠j → readTriple p v i≠readTriple p v j) ↔
    distinct3 (readTriple p v 0) (readTriple p v 1) (readTriple p v 2)=true := by
    constructor
    · intro h
      simp [distinct3,h 0 1 (by decide),h 0 2 (by decide),h 1 2 (by decide)]
    · intro h i j ij
      simp only [distinct3,Bool.and_eq_true,bne_iff_ne] at h
      rcases three i with rfl|rfl|rfl <;> rcases three j with rfl|rfl|rfl <;> grind
  have reduce (i : Fin 6) : fits (p (prevSide i)) (p i) (legColor i)=true ↔
      ∀ k, distinct3 (readTriple p (i,k) 0) (readTriple p (i,k) 1) (readTriple p (i,k) 2)=true := by
    have rules (P : Fin 4 → Prop) : (∀ k,P k) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
      ⟨fun h => ⟨h _,h _,h _,h _⟩,fun h k => by rcases four k with rfl|rfl|rfl|rfl <;> simp_all⟩
    rw [rules]
    simp [fits,readTriple,readPort,entry,readSite,and_assoc]
  constructor
  · intro h v; exact (one v).mpr ((reduce v.1).mp (h v.1) v.2)
  · intro h i; exact (reduce i).mpr (fun k => (one (i,k)).mp (h _))

def Inside (I : Type) [Positioned I] (e : Edge) := ∃ a : I × Site, placed a.1 a.2=e
def Exterior (I : Type) [Positioned I] := {f : Edge → Color // (∀ t, legal f t) ∧ ∀ e, ¬Inside I e → f e=periodic e}
abbrev LocalColoring := {p : Fin 6 → Petal // AllVerticesFit p}

noncomputable def insert {I : Type} [Positioned I] (p : I → LocalColoring) (e : Edge) : Color := by
  classical
  exact if h : Inside I e then
    faceColor (origin h.choose.1) + readSite (p h.choose.1).val h.choose.2 else periodic e

theorem insert_site {I : Type} [Positioned I] (p : I → LocalColoring) (a : I) (s : Site) :
    insert p (placed a s)=faceColor (origin a)+readSite (p a).val s := by
  classical
  have h : Inside I (placed a s) := ⟨(a,s),rfl⟩
  have pair := placed_unique h.choose_spec
  simp only [insert,dif_pos h,pair.1,pair.2]

theorem outward {I : Type} [Positioned I] (a : I) (v : Corner) (k : Fin 3) (u : Terminal) (h : entry v k=.inr u) :
    ¬Inside I (shift (origin a) (terminal u)) := by
  intro ⟨⟨b,s⟩,eqn⟩
  have phys := incidence.1 v k
  simp only [h,portEdge,Sum.elim_inr] at phys
  have edge : slot (placedCorner a v) (terminal u).dir=placed b s := by
    change slot (move _ _) _=_
    rw [move_slot,phys,eqn]
  obtain ⟨z,hz⟩ := touches_corner _ _ _ _ edge
  have ab := corners_separate hz
  subst b
  have nd := congrArg Edge.dir eqn
  have nx := congrArg Edge.x eqn
  have ny := congrArg Edge.y eqn
  apply terminal_external u s
  cases ht : terminal u with | mk d x y =>
    cases hs : site s with | mk e l m =>
      simp only [placed,ht,hs,shift,Int.add_right_inj] at nd nx ny
      simp_all

theorem insert_read {I : Type} [Positioned I] (p : I → LocalColoring) (a : I) (v : Corner) (k : Fin 3) :
    insert p (slot (placedCorner a v) (portEdge (entry v k)).dir)=faceColor (origin a)+readTriple (p a).val v k := by
  change insert p (slot (move _ _) _)=_
  rw [move_slot,incidence.1]
  cases he : entry v k with
  | inl s => simpa only [readTriple,he,readPort,portEdge,Sum.elim_inl] using insert_site p a s
  | inr u =>
    have out := outward a v k u he
    simp only [readTriple,he,readPort,portEdge,Sum.elim_inr,insert,dif_neg out,
      translated_periodic _ _ (periodic_term u).2,(periodic_term u).1]

theorem insert_legal {I : Type} [Positioned I] (p : I → LocalColoring) (t : Tri) : legal (insert p) t := by
  classical
  by_cases h : ∃ a : I, ∃ v, t=placedCorner a v
  · obtain ⟨a,v,rfl⟩ := h
    intro i j ij
    obtain ⟨u,rfl⟩ := all_directions v i
    obtain ⟨s,rfl⟩ := all_directions v j
    rw [insert_read,insert_read]
    have diff := (legal_corners _).mp (p a).property v u s (fun eqn => ij (eqn ▸ rfl))
    have cancel : ∀ a b d : Color, b≠d → a+b≠a+d := by decide
    exact cancel _ _ _ diff
  · have out (i : Fin 3) : ¬Inside I (slot t i) := by
      intro ⟨⟨a,s⟩,hs⟩
      exact h ⟨a,touches_corner _ _ _ _ hs.symm⟩
    intro i j ij
    simp only [insert,dif_neg (out i),dif_neg (out j)]
    exact periodic_legal t i j ij

noncomputable def extend {I : Type} [Positioned I] (p : I → LocalColoring) : Exterior I :=
  ⟨insert p,insert_legal p,fun e h => by simp [insert,h]⟩

end MuThree.Honeycomb.Patches
