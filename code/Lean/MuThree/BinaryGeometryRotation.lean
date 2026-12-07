import MuThree.BinaryGeometryWeb

/-! ## Rotation system of the actual binary perimeter and its chords

Vertices are the named sites on the boundary walk in BinaryGeometryMinimal.
The extra dart exists exactly at an endpoint of a chord. The clockwise
local ordering puts that dart in the interior sector of the perimeter.
-/

namespace MuThree.BinaryGeometry.Rotation

open BinaryRail Minimal Minimal.Role Web

abbrev sites (word : List Move) := start :: rest word
abbrev Vertex (word : List Move) := {v : Site // v ∈ sites word}
abbrev Index (word : List Move) := Fin (sites word).length

def atIndex (word : List Move) (i : Index word) : Vertex word :=
  ⟨(sites word)[i.val], List.getElem_mem i.isLt⟩

noncomputable def indexOf (word : List Move) (v : Vertex word) : Index word :=
  let spec := List.mem_iff_getElem.mp v.property
  ⟨Classical.choose spec, Classical.choose (Classical.choose_spec spec)⟩

theorem at_indexOf (v : Vertex word) : atIndex word (indexOf word v) = v := by
  apply Subtype.ext
  exact Classical.choose_spec (Classical.choose_spec (List.mem_iff_getElem.mp v.property))

theorem indexOf_at (i : Index word) : indexOf word (atIndex word i) = i := by
  have eq := congrArg Subtype.val (at_indexOf (atIndex word i))
  apply Fin.ext
  apply List.getElem?_inj (indexOf word _).isLt (boundary_nodup word)
  rw [List.getElem?_eq_getElem (indexOf word _).isLt,List.getElem?_eq_getElem i.isLt]
  exact congrArg some eq

def forwardNat (length k : Nat) := if k+1 < length then k+1 else 0

def backwardNat (length k : Nat) := if 0<k then k-1 else length-1

def forward (i : Index word) : Index word :=
  ⟨forwardNat (sites word).length i.val,by
    unfold forwardNat
    split <;> simp_all [sites]⟩

def backward (i : Index word) : Index word :=
  ⟨backwardNat (sites word).length i.val,by
    have := i.isLt
    unfold backwardNat
    split <;> omega⟩

theorem forward_backward (i : Index word) : forward (backward i) = i := by
  apply Fin.ext
  change forwardNat _ (backwardNat _ i.val) = i.val
  have := i.isLt
  unfold forwardNat backwardNat
  split <;> split <;> omega

theorem backward_forward (i : Index word) : backward (forward i) = i := by
  apply Fin.ext
  change backwardNat _ (forwardNat _ i.val) = i.val
  have := i.isLt
  unfold backwardNat forwardNat
  split <;> split <;> omega

noncomputable def nextSite (v : Vertex word) := atIndex word (forward (indexOf word v))
noncomputable def prevSite (v : Vertex word) := atIndex word (backward (indexOf word v))

theorem next_prev (v : Vertex word) : nextSite (prevSite v) = v := by
  simp [nextSite,prevSite,indexOf_at,forward_backward,at_indexOf]

theorem prev_next (v : Vertex word) : prevSite (nextSite v) = v := by
  simp [nextSite,prevSite,indexOf_at,backward_forward,at_indexOf]

def partnerSite (v : Vertex word) : Vertex word :=
  ⟨(v.val.1,mateRole v.val.2),mate_mem word v.val v.property⟩

theorem partner_partner (v : Vertex word) : partnerSite (partnerSite v) = v := by
  apply Subtype.ext
  obtain ⟨⟨i,r⟩,_⟩ := v
  cases r <;> rfl

def branching (v : Vertex word) : Bool :=
  match v.val.2 with | .source | .target => true | .bend _ => false

theorem branching_partner (v : Vertex word) : branching (partnerSite v) = branching v := by
  obtain ⟨⟨i,r⟩,_⟩ := v
  cases r <;> rfl

inductive Direction where
  | forward | backward | chord
  deriving DecidableEq

structure Dart (word : List Move) where
  vertex : Vertex word
  dir : Direction
  valid : dir = .chord → branching vertex

theorem dart_ext {a b : Dart word} (v : a.vertex=b.vertex) (h : a.dir=b.dir) : a=b := by
  cases a; cases b; simp_all

noncomputable def inverse (d : Dart word) : Dart word :=
  match hd : d.dir with
  | .forward => ⟨nextSite d.vertex,.backward,by intro h; contradiction⟩
  | .backward => ⟨prevSite d.vertex,.forward,by intro h; contradiction⟩
  | .chord => ⟨partnerSite d.vertex,.chord,fun _ => by rw [branching_partner]; exact d.valid hd⟩

private def spin (three : Bool) : Direction → Direction
  | .forward => if three then .chord else .backward
  | .backward => .forward
  | .chord => .backward

private def unspin (three : Bool) : Direction → Direction
  | .backward => if three then .chord else .forward
  | .forward => .backward
  | .chord => .forward

def rotate (d : Dart word) : Dart word :=
  ⟨d.vertex,spin (branching d.vertex) d.dir, by
    intro h
    cases hb : branching d.vertex <;> cases hd : d.dir <;> simp_all [spin]⟩

def unrotate (d : Dart word) : Dart word :=
  ⟨d.vertex,unspin (branching d.vertex) d.dir, by
    intro h
    cases hb : branching d.vertex <;> cases hd : d.dir <;> simp_all [unspin]⟩

theorem rotate_cancel (d : Dart word) :
    rotate (unrotate d) = d ∧ unrotate (rotate d) = d := by
  have valid := d.valid
  constructor <;> apply dart_ext
  all_goals first | rfl |
    cases hb : branching d.vertex <;> cases hd : d.dir <;> simp_all [rotate,unrotate,spin,unspin]

theorem inverse_cancel (d : Dart word) : inverse (inverse d) = d := by
  cases d with
  | mk v dir valid =>
    cases dir <;> apply dart_ext <;>
      simp [inverse,next_prev,prev_next,partner_partner]

/-- Side-map of the binary dissection. Its next permutation is "reverse the
traversed edge, then turn one slot at its terminal vertex". -/
noncomputable def sideMap (word : List Move) : SideMap (Dart word) (Vertex word) where
  reverse := inverse
  next d := rotate (inverse d)
  prev d := inverse (unrotate d)
  tail := Dart.vertex
  reverse_reverse := inverse_cancel
  prev_next d := by rw [(rotate_cancel _).2,inverse_cancel]
  next_prev d := by rw [inverse_cancel,(rotate_cancel _).1]
  endpoint _ := rfl

theorem outer_step (v : Vertex word) :
    (sideMap word).next ⟨v,.forward,by intro h; contradiction⟩ = ⟨nextSite v,.forward,by intro h; contradiction⟩ := by
  apply dart_ext <;> rfl

theorem named_corner_turn (d : Dart word) :
    (sideMap word).reverse ((sideMap word).cornerStep d) = unrotate (inverse d) := by
  change inverse (inverse (unrotate (inverse d))) = _
  exact inverse_cancel _

private theorem perimeter_get (a here : Site) (vs : List Site) (i : Nat)
    (bound : i < (here::vs).length) :
    ((here::vs)[i],((here::vs)[i+1]?).getD a) ∈ perimeter a here vs := by
  induction vs generalizing here i with
  | nil =>
    have eq : i=0 := by simp at bound; omega
    simp [eq,perimeter]
  | cons x xs ih =>
    cases i with
    | zero => simp [perimeter]
    | succ i =>
      have h := ih x i (by simp at bound; simp; omega)
      exact List.mem_cons_of_mem _ h

theorem perimeter_next (v : Vertex word) :
    (v.val,(nextSite v).val) ∈ perimeter start start (rest word) := by
  let i := indexOf word v
  have h := perimeter_get start start (rest word) i.val i.isLt
  have source : (sites word)[i.val] = v.val := congrArg Subtype.val (at_indexOf v)
  change ((sites word)[i.val],((sites word)[i.val+1]?).getD start) ∈ _ at h
  rw [source] at h
  have next : (nextSite v).val = ((sites word)[i.val+1]?).getD start := by
    change (sites word)[forwardNat _ i.val]'(forward i).isLt = _
    by_cases test : i.val+1 < (sites word).length
    · simp only [forwardNat,if_pos test,List.getElem?_eq_getElem test,Option.getD_some]
    · have none := List.getElem?_eq_none (l := sites word) (Nat.le_of_not_gt test)
      simp only [forwardNat,if_neg test,none,Option.getD_none]
      rfl
  simpa [next] using h

theorem named_bipartition (word : List Move) :
    ∃ χ : Vertex word → Bool, ∀ d : Dart word,
      χ ((sideMap word).tail d) ≠ χ ((sideMap word).tail ((sideMap word).reverse d)) := by
  obtain ⟨color,proper⟩ := polygon_bipartite word
  refine ⟨fun v => color v.val,?_⟩
  rintro ⟨v,dir,val⟩
  cases dir with
  | forward => exact proper _ (List.mem_append_left _ (perimeter_next v))
  | backward =>
    have h := proper _ (List.mem_append_left _ (perimeter_next (prevSite v)))
    simpa [sideMap,inverse,next_prev] using Ne.symm h
  | chord =>
    have h := proper _ (List.mem_append_right _ (chord_position word v.val v.property))
    change color v.val ≠ color (v.val.1,mateRole v.val.2)
    obtain ⟨⟨i,r⟩,hv⟩ := v
    cases r with
    | source => exact h
    | target => exact Ne.symm h
    | bend j => exact Bool.noConfusion (val rfl)

theorem binary_web_bipartite (word : List Move) :
    ∃ ψ : Dart word → Bool, ∀ e : HalfEdge (Dart word),
      ψ e.1 ≠ ψ ((sideMap word).partner e).1 := by
  obtain ⟨χ,h⟩ := named_bipartition word
  exact lift_bipartition _ χ h

private theorem corner_iter (d : Dart word) (n : Nat) :
    iter (sideMap word).cornerStep n d = inverse (iter unrotate n (inverse d)) := by
  induction n with
  | zero => exact (inverse_cancel d).symm
  | succ n ih =>
    rw [iter,ih]
    change inverse (unrotate (inverse (inverse _))) = _
    rw [inverse_cancel]
    rfl

private theorem local_period (d : Dart word) :
    Period unrotate d (if branching d.vertex then 3 else 2) := by
  obtain ⟨v,r,h⟩ := d
  by_cases branch : branching v = true
  · simp only [branch,if_true]
    refine ⟨by decide, ?_, ?_⟩
    · apply dart_ext
      · rfl
      · cases r <;> simp [iter,unrotate,unspin,branch]
    · intro k hk hkn eq
      have size : k=1 ∨ k=2 := by omega
      have same := congrArg Dart.dir eq
      rcases size with rfl | rfl <;> cases r <;> simp [iter,unrotate,unspin,branch] at same
  · have branch' : branching v = false := by simpa using branch
    simp only [branch',Bool.false_eq_true,if_false]
    refine ⟨by decide, ?_, ?_⟩
    · apply dart_ext
      · rfl
      · cases r <;> simp_all [iter,unrotate,unspin]
    · intro k hk hkn eq
      have size : k=1 := by omega
      have same := congrArg Dart.dir eq
      subst k
      cases r <;> simp_all [iter,unrotate,unspin]

theorem corner_degree (d : Dart word) :
    Period (sideMap word).cornerStep d (if branching (inverse d).vertex then 3 else 2) := by
  obtain ⟨h1,h2,h3⟩ := local_period (inverse d)
  refine ⟨h1, ?_, ?_⟩
  · rw [corner_iter,h2,inverse_cancel]
  · intro k hk hkn eq
    rw [corner_iter] at eq
    have same := congrArg inverse eq
    rw [inverse_cancel] at same
    exact h3 k hk hkn same

theorem binary_web_corner_period (d : Dart word) :
    Period (sideMap word).faceStep (d,.across)
      (2 * (if branching (inverse d).vertex then 3 else 2)) :=
  corner_period _ d _ (corner_degree d)

end MuThree.BinaryGeometry.Rotation
