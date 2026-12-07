import MuThree.BinaryGeometryFaces

/-! ## Minimality from the oriented polygon perimeter (Section 3G)

The drawing has all red vertices on the perimeter. Direct this cycle
coherently and direct every chord from its octagonal end to its hexagonal
end. Each proper nonempty subset then has a strict shortage of internal
edges for its prescribed outdegrees, uniformly over all binary words.
-/

namespace MuThree.BinaryGeometry.Minimal
open BinaryRail

abbrev Arc (V : Type) := V × V

/-- Successive edges from 'here' via xs, returning to the starting vertex. -/
def perimeter (start here : V) : List V → List (Arc V)
  | [] => [(here,start)]
  | v::vs => (here,v) :: perimeter start v vs

private theorem follow_forward (P : V → Prop) (start here : V) (vs : List V)
    (propagate : ∀ e ∈ perimeter start here vs, P e.1 → P e.2) (h : P here) :
    ∀ v ∈ here::vs, P v := by
  induction vs generalizing here with
  | nil => simpa using h
  | cons x xs ih =>
    have hx := propagate (here,x) (by simp [perimeter]) h
    exact List.forall_mem_cons.mpr ⟨h,ih x (fun e he => propagate e (by simp [perimeter,he])) hx⟩

private theorem follow_to_end (P : V → Prop) (start here : V) (vs : List V)
    (propagate : ∀ e ∈ perimeter start here vs, P e.1 → P e.2)
    (hit : ∃ v ∈ here::vs, P v) : P start := by
  induction vs generalizing here with
  | nil =>
    apply propagate (here,start) (by simp [perimeter])
    simpa using hit
  | cons x xs ih =>
    apply ih x (fun e he => propagate e (by simp [perimeter,he]))
    rcases hit with ⟨v,hv,pv⟩
    rcases List.mem_cons.mp hv with rfl | ht
    · exact ⟨x, by simp, propagate (v,x) (by simp [perimeter]) pv⟩
    · exact ⟨v,ht,pv⟩

theorem perimeter_exit (P : V → Prop) (start : V) (vs : List V)
    (hit : ∃ v ∈ start::vs, P v) (miss : ∃ v ∈ start::vs, ¬ P v) :
    ∃ e ∈ perimeter start start vs, P e.1 ∧ ¬ P e.2 := by
  classical
  apply Classical.byContradiction
  intro noExit
  have propagate : ∀ e ∈ perimeter start start vs, P e.1 → P e.2 := by
    intro e he hu
    exact Classical.byContradiction (fun hv => noExit ⟨e,he,hu,hv⟩)
  have hs := follow_to_end P start start vs propagate hit
  obtain ⟨v,hv,hp⟩ := miss
  exact hp (follow_forward P start start vs propagate hs v hv)

private def sumOver (f : V → Nat) (xs : List V) := (xs.map f).sum

private theorem sum_add (xs : List V) (f g : V → Nat) :
    sumOver (fun x => f x + g x) xs = sumOver f xs + sumOver g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change _ + sumOver _ xs = (_ + sumOver f xs) + (_ + sumOver g xs)
    rw [ih]
    dsimp
    omega

private theorem sum_mono (xs : List V) (f g : V → Nat) (h : ∀ x ∈ xs, f x ≤ g x) :
    sumOver f xs ≤ sumOver g xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    apply Nat.add_le_add (h x (by simp))
    exact ih (fun y hy => h y (by simp [hy]))

private theorem indicator [DecidableEq V] (xs : List V) (hn : xs.Nodup) (v : V) :
    sumOver (fun x => if v = x then 1 else 0) xs = if v ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp [sumOver]
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hn
    change (if v = x then 1 else 0) + sumOver _ xs = _
    rw [ih ht]
    by_cases eq : v = x <;> simp_all

def outdegree [DecidableEq V] (es : List (Arc V)) (v : V) :=
  es.countP (fun e => decide (e.1 = v))

private theorem degreeSum [DecidableEq V] (vs : List V) (hn : vs.Nodup) (es : List (Arc V)) :
    sumOver (outdegree es) vs = es.countP (fun e => decide (e.1 ∈ vs)) := by
  induction es with
  | nil =>
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      change 0 + sumOver _ vs = 0
      rw [ih (List.nodup_cons.mp hn).2]
      rfl
  | cons e es ih =>
    have eq : outdegree (e::es) = fun v => outdegree es v + (if e.1=v then 1 else 0) := by
      funext v
      simp [outdegree,List.countP_cons]
    rw [eq, sum_add, ih, indicator _ hn]
    simp [List.countP_cons]

private theorem cut_balance [DecidableEq V] (vs : List V) (es : List (Arc V)) :
    es.countP (fun e => decide (e.1 ∈ vs)) =
      es.countP (fun e => decide (e.1 ∈ vs ∧ e.2 ∈ vs)) +
      es.countP (fun e => decide (e.1 ∈ vs ∧ e.2 ∉ vs)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases a : e.1 ∈ vs <;> by_cases b : e.2 ∈ vs <;>
      simp [a,b] at * <;> omega

def internalEdge [DecidableEq V] (vs : List V) (e : Arc V) :=
  decide (e.1 ∈ vs ∧ e.2 ∈ vs)

/-- With one edge leaving the subset, even an arbitrary new list of directed
edges of the same size as the induced edge set cannot meet all its quotas. -/
theorem shortage [DecidableEq V] (vs : List V) (hn : vs.Nodup) (graph alt : List (Arc V))
    (exit : ∃ e ∈ graph, e.1 ∈ vs ∧ e.2 ∉ vs)
    (size : alt.length = graph.countP (internalEdge vs)) :
    ¬ ∀ v ∈ vs, outdegree graph v ≤ outdegree alt v := by
  unfold internalEdge at size
  intro reaches
  have enough := sum_mono vs _ _ reaches
  rw [degreeSum vs hn,degreeSum vs hn] at enough
  have balance := cut_balance vs graph
  have positive : 0 < graph.countP (fun e => decide (e.1 ∈ vs ∧ e.2 ∉ vs)) := by
    apply List.countP_pos_iff.mpr
    simpa using exit
  have bound : alt.countP (fun e => decide (e.1 ∈ vs)) ≤ alt.length := List.countP_le_length
  omega

/-- A site is a corner of a single cap or letter. Every piece owns one chord,
and the auxiliary corners occur only along one of the two perimeter routes. -/
inductive Role where
  | source | target | bend (j : Nat)
  deriving DecidableEq

inductive Block where
  | leftCap | rightCap | hexagon | rung
  deriving DecidableEq

open Role Block

def upper : Block → List Role
  | leftCap => [target]
  | hexagon => [source,bend 0,bend 1,bend 2,bend 3,target]
  | rung => [bend 0,target]
  | .rightCap => [bend 0,target,bend 2,bend 3,bend 4,bend 5]

def lower : Block → List Role
  | leftCap => [bend 0,bend 1,bend 2,bend 3,source]
  | hexagon => []
  | rung => [bend 1,source]
  | .rightCap => [bend 1,source]

abbrev Site := Nat × Role

def tagged (i : Nat) (roles : List Role) : List Site := roles.map fun r => (i,r)

def along (side : Block → List Role) (i : Nat) : List Block → List Site
  | [] => []
  | p::ps => tagged i (side p) ++ along side (i+1) ps

def chords (i : Nat) : List Block → List (Arc Site)
  | [] => []
  | _::ps => ((i,source),(i,target)) :: chords (i+1) ps

def tailBlocks (word : List Move) : List Block :=
  (word.map fun m => match m with | .A => hexagon | .D => rung) ++ [.rightCap]

def start : Site := (0,target)

def rest (word : List Move) : List Site :=
  along upper 1 (tailBlocks word) ++ (along lower 0 (leftCap :: tailBlocks word)).reverse

def polygon (word : List Move) : List (Arc Site) :=
  perimeter start start (rest word) ++ chords 0 (leftCap :: tailBlocks word)

private def occ [DecidableEq V] (v : V) (xs : List V) := xs.countP (fun x => decide (x=v))

private theorem occ_append [DecidableEq V] (v : V) (xs ys : List V) :
    occ v (xs++ys) = occ v xs + occ v ys := List.countP_append

private theorem occ_pos [DecidableEq V] (v : V) (xs : List V) : 0 < occ v xs ↔ v ∈ xs := by
  simp [occ]

private theorem occ_tagged (j i : Nat) (r : Role) (xs : List Role) :
    occ (j,r) (tagged i xs) = if i=j then occ r xs else 0 := by
  induction xs with
  | nil => simp [occ,tagged]
  | cons x xs ih =>
    change occ _ ((i,x) :: tagged i xs) = _
    simp only [occ,List.countP_cons] at *
    by_cases hi : i=j <;> by_cases hr : x=r <;> simp_all <;> exact ih

private theorem withinBlock (b : Block) (r : Role) :
    occ r (upper b) + occ r (lower b) ≤ 1 := by
  cases b <;> cases r <;> simp [occ, upper, lower, List.countP_cons] <;> grind

private theorem index_bounds (side : Block → List Role) (i : Nat) (bs : List Block)
    (v : Site) (mem : v ∈ along side i bs) : i ≤ v.1 ∧ v.1 < i+bs.length := by
  induction bs generalizing i with
  | nil => simp [along] at mem
  | cons b bs ih =>
    obtain head | tail := List.mem_append.mp mem
    · obtain ⟨r,_,rfl⟩ := List.mem_map.mp head
      simp
    · have bounds := ih (i+1) tail
      simp only [List.length_cons]
      omega

private theorem pairedBound (bs : List Block) (i j : Nat) (r : Role) :
    occ (j,r) (along upper i bs) + occ (j,r) (along lower i bs) ≤ 1 := by
  induction bs generalizing i with
  | nil => simp [along,occ]
  | cons b bs ih =>
    simp only [along, occ_append, occ_tagged]
    by_cases eq : i=j
    · subst j
      have zeroTail (side : Block → List Role) : occ (i,r) (along side (i+1) bs) = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro pos
        have bound := (index_bounds _ _ _ _ ((occ_pos ..).mp pos)).1
        change i+1 ≤ i at bound
        omega
      simpa [zeroTail] using withinBlock b r
    · simpa [eq] using ih (i+1)

private theorem boundary_eq (word : List Move) :
    start :: rest word = along upper 0 (leftCap :: tailBlocks word) ++
      (along lower 0 (leftCap :: tailBlocks word)).reverse := rfl

private theorem perimeter_out (start here : Site) (vs : List Site) (v : Site) :
    outdegree (perimeter start here vs) v = occ v (here::vs) := by
  induction vs generalizing here with
  | nil => simp [perimeter,outdegree,occ]
  | cons x xs ih =>
    simp only [perimeter,outdegree,occ,List.countP_cons] at *
    rw [ih]

private theorem chord_out (i j : Nat) (bs : List Block) (r : Role) :
    outdegree (chords i bs) (j,r) =
      if i ≤ j ∧ j < i+bs.length ∧ r=source then 1 else 0 := by
  induction bs generalizing i with
  | nil => simp [chords,outdegree]; omega
  | cons b bs ih =>
    change outdegree (((i,source),(i,target)) :: chords (i+1) bs) (j,r) = _
    simp only [outdegree,List.countP_cons] at *
    rw [ih]
    by_cases hi : i=j <;> by_cases hr : r=source <;> simp_all <;> grind

/-- Each site has exactly one outgoing perimeter edge. Only the source
(octagon) of a chord has a second outgoing edge. -/
theorem prescribed_outdegree (word : List Move) (v : Site) (mem : v ∈ start::rest word) :
    outdegree (polygon word) v = if v.2 = source then 2 else 1 := by
  obtain ⟨j,r⟩ := v
  let bs := leftCap :: tailBlocks word
  have bound := pairedBound bs 0 j r
  rw [boundary_eq] at mem
  have bounds : 0 ≤ j ∧ j < 0+bs.length := by
    rcases List.mem_append.mp mem with h | h
    · exact index_bounds upper 0 bs (j,r) h
    · exact index_bounds lower 0 bs (j,r) (List.mem_reverse.mp h)
  have pos := (occ_pos ..).mpr mem
  rw [occ_append] at pos
  have rev : ∀ xs : List Site, occ (j,r) xs.reverse = occ (j,r) xs := by
    intro xs
    simp [occ]
  have occOne : occ (j,r) (start :: rest word) = 1 := by
    rw [boundary_eq,occ_append,rev]
    rw [rev] at pos
    change _ + _ = 1
    dsimp [bs] at bound
    omega
  change (perimeter start start (rest word) ++ chords 0 bs).countP _ = _
  rw [List.countP_append]
  change outdegree (perimeter start start (rest word)) (j,r) + outdegree (chords 0 bs) (j,r) = _
  rw [perimeter_out,occOne,chord_out]
  by_cases hr : r=source <;> simp_all

theorem polygon_shortage (word : List Move) (selected : List Site) (hn : selected.Nodup)
    (hit : ∃ v ∈ start :: rest word, v ∈ selected)
    (miss : ∃ v ∈ start :: rest word, v ∉ selected)
    (alt : List (Arc Site))
    (size : alt.length = (polygon word).countP (internalEdge selected)) :
    ¬ ∀ v ∈ selected, outdegree (polygon word) v ≤ outdegree alt v := by
  obtain ⟨e,he,hp⟩ := perimeter_exit (fun x => x ∈ selected) start _ hit miss
  exact shortage selected hn _ alt ⟨e,List.mem_append_left _ he,hp⟩ size

inductive DirectedWalk (graph : List (Arc V)) (source : V) : V → Prop where
  | start : DirectedWalk graph source source
  | step {u v} : DirectedWalk graph source u → (u,v) ∈ graph → DirectedWalk graph source v

theorem polygon_strong (word : List Move) (u v : Site)
    (hu : u ∈ start::rest word) (hv : v ∈ start::rest word) :
    DirectedWalk (polygon word) u v := by
  let seen := DirectedWalk (polygon word) u
  have propagate : ∀ e ∈ perimeter start start (rest word), seen e.1 → seen e.2 := by
    rintro ⟨x,y⟩ e h
    exact DirectedWalk.step h (List.mem_append_left _ e)
  have reachStart := follow_to_end seen start start (rest word) propagate ⟨u,hu,.start⟩
  exact follow_forward seen start start (rest word) propagate reachStart v hv

/-- No orientation of the edges induced on a proper nonempty set can supply
outdegree two at every selected octagon and one at every selected hexagon.
Only the cardinality of the competing edge list is needed for this obstruction. -/
theorem binary_red_graph_minimal (word : List Move) (selected : List Site) (hn : selected.Nodup)
    (within : ∀ v ∈ selected, v ∈ start::rest word) (nonempty : selected ≠ [])
    (proper : ∃ v ∈ start::rest word, v ∉ selected) (alt : List (Arc Site))
    (size : alt.length = (polygon word).countP (internalEdge selected)) :
    ¬ ∀ v ∈ selected, (if v.2 = source then 2 else 1) ≤ outdegree alt v := by
  intro fit
  have hit : ∃ v ∈ start::rest word, v ∈ selected := by
    cases selected with
    | nil => contradiction
    | cons v vs => exact ⟨v,within v (by simp),by simp⟩
  apply polygon_shortage word selected hn hit proper alt size
  intro v hv
  rw [prescribed_outdegree word v (within v hv)]
  exact fit v hv

theorem boundary_nodup (word : List Move) : (start::rest word).Nodup := by
  apply List.nodup_iff_count.mpr
  rintro ⟨j,r⟩
  rw [boundary_eq,List.count_append,List.count_reverse]
  have changeCount (xs : List Site) : xs.count (j,r) = occ (j,r) xs := by
    simp only [List.count_eq_countP, occ]
    congr 1
    funext x
    cases eq : x == (j,r) <;> simp_all
  rw [changeCount,changeCount]
  exact pairedBound _ 0 j r

def mateRole : Role → Role
  | source => target
  | target => source
  | bend n => bend n

private theorem lookupParts (bs : List Block) (i : Nat) (v : Site) :
    v ∈ along upper i bs ∨ v ∈ along lower i bs ↔
      (v.1,mateRole v.2) ∈ along upper i bs ∨ (v.1,mateRole v.2) ∈ along lower i bs := by
  obtain ⟨j,r⟩ := v
  induction bs generalizing i with
  | nil => simp [along]
  | cons b bs ih =>
    have localMate : (r ∈ upper b ∨ r ∈ lower b) ↔ mateRole r ∈ upper b ∨ mateRole r ∈ lower b := by
      cases b <;> cases r <;> simp [upper,lower,mateRole]
    simp [along, tagged]
    specialize ih (i+1)
    grind

theorem mate_mem (word : List Move) (v : Site) (h : v ∈ start::rest word) :
    (v.1,mateRole v.2) ∈ start::rest word := by
  rw [boundary_eq] at *
  simp only [List.mem_append, List.mem_reverse] at *
  exact (lookupParts _ 0 v).mp h

theorem chord_position (word : List Move) (v : Site) (h : v ∈ start::rest word) :
    ((v.1,source),(v.1,target)) ∈ chords 0 (leftCap::tailBlocks word) := by
  have helper (i j : Nat) (bs : List Block) (lo : i ≤ j) (hi : j < i+bs.length) :
      ((j,source),(j,target)) ∈ chords i bs := by
    induction bs generalizing i with
    | nil => simp at hi; omega
    | cons b bs ih =>
      by_cases eq : i=j
      · simp [chords,eq]
      · exact List.mem_cons_of_mem _ (ih (i+1) (by omega) (by simp at hi; omega))
  rw [boundary_eq] at h
  rcases List.mem_append.mp h with h | h
  · have bounds := index_bounds upper 0 _ _ h
    exact helper _ _ _ bounds.1 bounds.2
  · have bounds := index_bounds lower 0 _ _ (List.mem_reverse.mp h)
    exact helper _ _ _ bounds.1 bounds.2

end MuThree.BinaryGeometry.Minimal
