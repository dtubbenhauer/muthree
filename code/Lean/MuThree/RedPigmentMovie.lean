import MuThree.BinaryGeometryFoamMovie
import MuThree.RedGrading

/-! The pigment movie of §3D on an arbitrary paired exact red graph.
Each incidence has a recorded long/short landing on its smoothed face.
The short-contact-free and bipartite hypotheses supply the pigmenting,
including all the elementary reflected zips and circle caps. -/
namespace MuThree.RedPigmentMovie
open RedGrading Pigments BinaryGeometry.FoamMovie BinaryGeometry.FoamColors

/-- Geometric inputs after unzipping the red edges. The red graph has
actual selected faces as vertices and one edge for each red contact.
An incidence's Boolean specifies whether that contact lies in the short
arc of its incident digon. The exterior is a matching of the boundary. -/
structure Drawing (G : Graph) where
  paired (v) : degree G v≤G.half v
  circleOrDigon (v) : grayPairs G v≤1
  exact : Exact G
  bipart : Fin G.v→Bool
  opposite (e) : bipart (G.ends e).1≠bipart (G.ends e).2
  shortLanding : Fin G.e→Bool→Bool
  noContact (e b) : shortLanding e b=false
  arcs : Nat

abbrev Leg {G : Graph} (D : Drawing G) := Fin D.arcs×Bool

def matchEnd {G : Graph} (D : Drawing G) (l : Leg D) : Leg D := (l.1,!l.2)

def faceAt (G : Graph) (e : Fin G.e) (b : Bool) := if b then (G.ends e).2 else (G.ends e).1

def arcColor {G : Graph} (D : Drawing G) (v : Fin G.v) (short : Bool) : Root :=
  primary (if short then !D.bipart v else D.bipart v)

def contactColor {G : Graph} (D : Drawing G) (e : Fin G.e) (b : Bool) :=
  arcColor D (faceAt G e b) (D.shortLanding e b)

private theorem primary_ne {b c : Bool} (h : b≠c) : primary b≠primary c := by cases b <;> cases c <;> simp_all [primary]

theorem distinct_contact {G : Graph} (D : Drawing G) (e : Fin G.e) : contactColor D e false≠contactColor D e true := by
  simpa [contactColor,arcColor,faceAt,D.noContact] using primary_ne (D.opposite e)

/-- Either end of the restored red edge receives the same color ζ.
The two branch colors may exchange their order around the second hub. -/
def redTriple {G : Graph} (D : Drawing G) (e : Fin G.e) (hub : Bool) : List Root :=
  [.zeta,contactColor D e hub,contactColor D e (!hub)]

theorem contact_trivalent {G : Graph} (D : Drawing G) (e : Fin G.e) (hub : Bool) : (redTriple D e hub).Nodup := by
  have diff:=distinct_contact D e
  have nz (s : Bool) : Root.zeta ≠ contactColor D e s := by
    unfold contactColor arcColor;cases D.shortLanding e s <;> cases D.bipart (faceAt G e s) <;> decide
  cases hub <;> simp [redTriple,nz,diff,Ne.symm diff]

theorem gray_trivalent {G : Graph} (D : Drawing G) (v : Fin G.v) :
    ([Root.zeta,arcColor D v false,arcColor D v true]:List Root).Nodup := by
  unfold arcColor;cases D.bipart v <;> decide

def fixedMiddle {G : Graph} (D : Drawing G) := ∃ χ : Leg D→Root,
  ((∀l,χ l=χ (matchEnd D l)) ∧ ∀l,χ l=.zeta) ∧
  ∀ η : Leg D→Root,((∀l,η l=η (matchEnd D l)) ∧ ∀l,η l=.zeta) → η=χ

theorem gray_middle {G : Graph} (D : Drawing G) : fixedMiddle D := by
  exact ⟨fun _=>.zeta,⟨fun _=>rfl,fun _=>rfl⟩,fun _ h=>funext h.2⟩

inductive Event (G : Graph) where
  | red (e : Fin G.e)
  | digon (v : Fin G.v) (j : Fin (grayPairs G v))
  | cap (v : Fin G.v)
  deriving DecidableEq

def events (G : Graph) : List (Event G) :=
  (List.finRange G.e).map .red ++ ((List.finRange G.v).flatMap fun v => (List.finRange (grayPairs G v)).map (.digon v)) ++
    (List.finRange G.v).map .cap

def colorStep {G : Graph} (D : Drawing G) : Event G→Local
  | .red e => .zip (contactColor D e false) (contactColor D e true) (distinct_contact D e)
  | .digon v _ => .zip (arcColor D v false) .zeta (by unfold arcColor;cases D.bipart v <;> decide)
  | .cap v => .circle (arcColor D v false)

def grade {G : Graph} : Event G→Int | .red _ | .digon .. => 1 | .cap _ => -2

def phase {G : Graph} : Event G→Nat | .red _ => 0 | .digon .. => 1 | .cap _ => 2

def ready {G : Graph} (done : List (Event G)) (s : Event G) := s∉done ∧ ∀ t, phase t<phase s → t∈done

def push {G : Graph} (done : List (Event G)) (s : Event G) := s::done

private theorem distinct (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt; simp [Fin.ext_iff];omega

private theorem member (i : Fin n) : i∈List.finRange n := List.mem_ofFn.mpr ⟨i,rfl⟩

private theorem digon_nodup (G : Graph) (xs : List (Fin G.v)) (nd : xs.Nodup) :
    (xs.flatMap fun v=> (List.finRange (grayPairs G v)).map (Event.digon v)).Nodup := by
  induction xs with
  | nil => simp
  | cons v vs ih =>
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨List.pairwise_map.mpr ((distinct _).imp (fun h eq=>h (by cases eq;rfl))),ih (List.nodup_cons.mp nd).2,?_⟩
    intro a ha b hb eq
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp ha
    obtain ⟨u,hu,uu⟩:=List.mem_flatMap.mp hb
    obtain ⟨k,_,rfl⟩:=List.mem_map.mp uu
    cases eq;exact (List.nodup_cons.mp nd).1 hu

private theorem once (G : Graph) : (events G).Nodup ∧ ∀s,s∈events G := by
  constructor
  · apply List.nodup_append.mpr
    refine ⟨List.nodup_append.mpr ⟨?_,digon_nodup _ _ (distinct _),?_⟩,?_,?_⟩
    · exact List.pairwise_map.mpr ((distinct _).imp (fun h eq=>h (Event.red.inj eq)))
    · rintro _ ha _ hb eq
      obtain ⟨j,_,rfl⟩:=List.mem_map.mp ha
      obtain ⟨u,_,hu⟩:=List.mem_flatMap.mp hb
      obtain ⟨k,_,rfl⟩:=List.mem_map.mp hu;cases eq
    · exact List.pairwise_map.mpr ((distinct _).imp (fun h eq=>h (Event.cap.inj eq)))
    · intro a ha b hb eq
      obtain ⟨k,_,rfl⟩:=List.mem_map.mp hb
      rcases List.mem_append.mp ha with h|h
      · obtain ⟨u,_,rfl⟩:=List.mem_map.mp h;cases eq
      · obtain ⟨u,_,hu⟩:=List.mem_flatMap.mp h
        obtain ⟨v,_,rfl⟩:=List.mem_map.mp hu;cases eq
  · intro s
    cases s with
    | red j => simp [events,member]
    | cap v => simp [events,member]
    | digon v j =>
      apply List.mem_append_left;apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨v,member _,List.mem_map.mpr ⟨j,member _,rfl⟩⟩

private theorem ordered (G : Graph) : (events G).Pairwise (fun a b => phase a≤phase b) := by
  have regions (t : Nat) (xs : List (Event G)) (h : ∀x∈xs,phase x=t) : xs.Pairwise (fun a b=>phase a≤phase b) := by
    apply List.pairwise_iff_forall_sublist.mpr
    intro a b hs
    rw [h a (hs.subset (by simp)),h b (hs.subset (by simp))];exact Nat.le_refl _
  let red := (List.finRange G.e).map (Event.red (G:=G))
  let dig := (List.finRange G.v).flatMap fun v=> (List.finRange (grayPairs G v)).map (Event.digon v)
  let caps := (List.finRange G.v).map (Event.cap (G:=G))
  have hr (x) (hx : x∈red) : phase x=0 := by obtain ⟨_,_,rfl⟩:=List.mem_map.mp hx;rfl
  have hd (x) (hx : x∈dig) : phase x=1 := by
    obtain ⟨_,_,h⟩:=List.mem_flatMap.mp hx;obtain ⟨_,_,rfl⟩:=List.mem_map.mp h;rfl
  have hc (x) (hx : x∈caps) : phase x=2 := by obtain ⟨_,_,rfl⟩:=List.mem_map.mp hx;rfl
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_append.mpr ⟨regions 0 _ hr,regions 1 _ hd,fun x hx y hy=>by rw [hr x hx,hd y hy];decide⟩,
    regions 2 _ hc,?_⟩
  intro a ha b hb;rcases List.mem_append.mp ha with h|h <;> rw [hc b hb]
  · rw [hr a h];decide
  · rw [hd a h];decide

theorem path (G : Graph) : Path ready push [] (events G) (events G).reverse := by
  obtain ⟨nd,all⟩:=once G
  simpa [ready,push] using walk_all phase (events G) [] (by simpa using nd) (by simpa using all) (ordered G)

end MuThree.RedPigmentMovie
