import MuThree.HoneycombExterior
import MuThree.HoneycombDisk

/-! Restriction and extension are inverse on the physical disk, including
the boundary legs. Its trivalent vertices are the triangles with at least
one chosen axial center; the third edge at a single-center triangle is
the cut boundary leg. -/
namespace MuThree.Honeycomb.Patches
open MuThree.Honeycomb

def triVertex (t : Tri) : Disk.Vertex := ⟨t.down,t.x,t.y⟩
def OnDisk (L : Nat) (t : Tri) := ∃ i, Disk.incident L (triVertex t) i
def used (L : Nat) (e : Edge) := ∃ t d, OnDisk L t ∧ slot t d=e

/-- Off-disk coordinates use the fixed periodic extension. They carry no
additional coloring choices. -/
def Fiber (I : Type) [Positioned I] (L : Nat) := {f : Edge → Color // (∀ t, OnDisk L t → legal f t) ∧
  ∀ e, ¬Inside I e → f e=periodic e}

abbrev DiskFiber (r L : Nat) := Fiber (Grid r) L

private theorem move_zero (c : Axial) (t : Tri) :
  Disk.centers (triVertex (move c t)) 0=add c (Disk.centers (triVertex t) 0) := by
  rcases t with ⟨d,x,y⟩
  cases d <;> simp [Disk.centers,triVertex,move,add] <;> omega

theorem corner_on_disk {r L} (hl : 8*r+2≤L) (g : Grid r) (v : Corner) : OnDisk L (placedCorner g v) := by
  have shape : ∀ i : Fin 6, ∀ k : Fin 4, inDisk 2 (Disk.centers (triVertex (corner (i,k))) 0) := by
    unfold inDisk; native_decide
  have b : inDisk 2 (Disk.centers (triVertex (corner v)) 0) := shape v.1 v.2
  have hi := g.1.isLt
  have hj := g.2.isLt
  refine ⟨0,?_⟩
  change inDisk L (Disk.centers (triVertex (move (origin g) (corner v))) 0)
  rw [move_zero]
  simp only [inDisk,origin,squareSites,add] at *
  omega

theorem patch_edges_used {r L} (hl : 8*r+2≤L) (a : Grid r) (s : Site) : used L (placed a s) := by
  obtain ⟨v,e⟩ := incident_corners s false
  refine ⟨placedCorner a v,(site s).dir,corner_on_disk hl _ _,?_⟩
  change slot (move _ _) _=_
  rw [move_slot,←e]
  have step : slot (attached (site s) false) (site s).dir=site s := by
    cases hs : site s with | mk _ _ _ => simp [attached,slot]
  rw [step]; rfl

def takePetal (f : Site → Color) (i : Fin 6) : Petal := ⟨f (i,0),f (i,1),f (i,2),f (i,3),f (i,4)⟩
private theorem five (i : Fin 5) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by revert i; decide
theorem read_take (f : Site → Color) (s : Site) : readSite (takePetal f) s=f s := by
  rcases s with ⟨i,j⟩
  rcases five j with rfl|rfl|rfl|rfl|rfl <;> rfl

def unpack {I : Type} [Positioned I] (f : Edge → Color) (a : I) : Fin 6 → Petal :=
  takePetal (fun s => f (placed a s) - faceColor (origin a))

private theorem add_cancel3 : ∀ a b : Color, a+(b-a)=b := by decide
private theorem sub_cancel3 : ∀ a b : Color, a+b-a=b := by decide

theorem read_unpack {I : Type} [Positioned I] {L : Nat} (f : Fiber I L) (a : I) (v : Corner) (k : Fin 3) :
    f.val (slot (placedCorner a v) (portEdge (entry v k)).dir)=faceColor (origin a)+readTriple (unpack f.val a) v k := by
  change f.val (slot (move _ _) _)=_
  rw [move_slot,incidence.1]
  cases he : entry v k with
  | inl s => simp only [readTriple,he,readPort,portEdge,Sum.elim_inl,unpack,read_take,add_cancel3]; rfl
  | inr u =>
    have out := outward a v k u he
    simp only [readTriple,he,readPort,portEdge,Sum.elim_inr,f.property.2 _ out,
      translated_periodic _ _ (periodic_term u).2,(periodic_term u).1]

def cut {I : Type} [Positioned I] {L : Nat} (hl : ∀ a : I, ∀ v, OnDisk L (placedCorner a v)) (f : Fiber I L) (a : I) : LocalColoring :=
  ⟨unpack f.val a,by
    apply (legal_corners _).mpr
    intro v i j ij same
    have p := f.property.1 _ (hl a v) _ _ (fun eqn => ij (incidence.2 v i j eqn))
    rw [read_unpack,read_unpack,same] at p
    exact p rfl⟩

noncomputable def glue {I : Type} [Positioned I] {L : Nat} (p : I → LocalColoring) : Fiber I L :=
  ⟨insert p,fun t _ => insert_legal p t,fun e h => by simp [insert,h]⟩

theorem cut_glue {I : Type} [Positioned I] {L : Nat} (hl : ∀ a : I, ∀ v, OnDisk L (placedCorner a v)) (p : I → LocalColoring) :
    cut hl (glue p)=p := by
  funext a
  apply Subtype.ext
  funext i
  simp only [cut,unpack,takePetal,glue,insert_site,sub_cancel3]
  cases h : (p a).val i with | mk _ _ _ _ _ => simp [readSite,h]

theorem glue_cut {I : Type} [Positioned I] {L : Nat} (hl : ∀ a : I, ∀ v, OnDisk L (placedCorner a v)) (f : Fiber I L) :
    glue (cut hl f)=f := by
  apply Subtype.ext
  funext e
  by_cases h : Inside I e
  · obtain ⟨⟨a,s⟩,rfl⟩ := h
    change insert _ _=_
    simp only [insert_site,cut,unpack,read_take,add_cancel3]
  · change insert _ _=_
    rw [f.property.2 e h]
    simp [insert,h]

abbrev restrict {r L} (hl : 8*r+2≤L) (f : DiskFiber r L) := cut (corner_on_disk hl) f
noncomputable abbrev put {r L} (p : Grid r → LocalColoring) : DiskFiber r L := glue p
theorem get_put {r L} (hl : 8*r+2≤L) (p : Grid r → LocalColoring) :
    restrict hl (put p)=p := cut_glue (corner_on_disk hl) p
theorem put_get {r L} (hl : 8*r+2≤L) (f : DiskFiber r L) :
    put (restrict hl f)=f := glue_cut (corner_on_disk hl) f

/-- The complete packing specified in the manuscript, including all signed
grid coordinates. For radii 0 and 1 its defining inequality has no solutions. -/
def Hex (L : Nat) := {q : Axial // 2≤L ∧ inDisk (L-2) (4*q.1,4*q.2)}
instance hexSites (L : Nat) : Positioned (Hex L) where
  ij g := g.val
  distinguish h := Subtype.ext h

theorem hex_on_disk (L : Nat) (g : Hex L) (v : Corner) : OnDisk L (placedCorner g v) := by
  have bound : ∀ i : Fin 6, ∀ k : Fin 4, inDisk 2 (Disk.centers (triVertex (corner (i,k))) 0) := by
    unfold inDisk; native_decide
  have localBound : inDisk 2 (Disk.centers (triVertex (corner v)) 0) := bound v.1 v.2
  obtain ⟨large,centered⟩ := g.property
  refine ⟨0,?_⟩
  change inDisk L (Disk.centers (triVertex (move (origin g) (corner v))) 0)
  rw [move_zero]
  simp only [inDisk,origin,hexSites,add] at *
  omega

theorem entire_packing (L : Nat) :
    (∀ f : Fiber (Hex L) L, glue (cut (hex_on_disk L) f)=f) ∧
    (∀p : Hex L → LocalColoring, cut (hex_on_disk L) (glue p)=p) :=
  ⟨glue_cut (hex_on_disk L),cut_glue (hex_on_disk L)⟩

/-- Every actual fixed-exterior coloring has exactly one independent
21-choice label at each flower, and all assignments occur. -/
theorem fixed_exterior_bijection {r L} (hl : 8*r+2≤L) :
    (∀ f : DiskFiber r L, put (restrict hl f)=f) ∧
    (∀ p : Grid r → LocalColoring, restrict hl (put p)=p) ∧
    flower.length=21 ∧ flower.Nodup ∧
    ∀ w, w∈flower ↔ ∃ p : LocalColoring, around (reduce ∘ p.val)=w ∧
      ∀ q : LocalColoring, around (reduce ∘ q.val)=w → q=p := by
  refine ⟨put_get hl,get_put hl,full_flower_census.1,full_flower_census.2.1,?_⟩
  intro w
  rw [full_flower_census.2.2 w]
  constructor
  · rintro ⟨p,⟨hp,hw⟩,uniq⟩
    exact ⟨⟨p,hp⟩,hw,fun q h => Subtype.ext (uniq _ q.property h)⟩
  · rintro ⟨p,hw,uniq⟩
    exact ⟨p.val,⟨p.property,hw⟩,fun q hq h => congrArg Subtype.val (uniq ⟨q,hq⟩ h)⟩

end MuThree.Honeycomb.Patches
