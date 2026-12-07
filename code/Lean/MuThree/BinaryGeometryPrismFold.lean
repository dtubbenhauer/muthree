import MuThree.BinaryGeometryMarkedCensus

/-! An arbitrary sequence of distinct polygon seams can be sewn by the
ordinary operation of deleting two trivalent vertices in separate connected
components and gluing their neighbors. An evaluation satisfying the general
three-leg spider gluing rule therefore loses exactly one tripod-closure
factor at every step. The rule quantifies over arbitrary graphs and makes
no reference to binary words, chosen seams, tables, or a target scalar. -/
namespace MuThree.BinaryGeometry.PrismFold
open BinaryRail MuThree.BinaryGeometry.Cells MuThree.BinaryGeometry.Web MuThree.BinaryGeometry.Disk
open MuThree.BinaryGeometry.Numbering MuThree.BinaryGeometry.PrismCut MuThree.BinaryGeometry.PrismTree

/-- A rotation system with trivalent ports. Dead hubs are excluded after surgery. -/
@[ext] structure Graph (H : Type) where
  live : H → Bool
  partner : (H × Port) → H × Port

/-- Delete two hubs and sew their three corresponding ports, reversing the
cyclic order. The graph on the surviving flags determines the closed web. -/
def joinAt {H : Type} [DecidableEq H] (g : Graph H) (a b : H) : Graph H where
  live h := g.live h && decide (h≠a ∧ h≠b)
  partner h := let q := g.partner h
               if q.1=a then g.partner (b,flipPort q.2)
               else if q.1=b then g.partner (a,flipPort q.2) else q

deriving instance DecidableEq for Band

def enabled (p : Layout) (chosen : List Join) (s : Side p) : Bool :=
  match owner p s.val.1 s.val.2 with | none => false | some (j,_) => decide (j∈chosen)

def forest (p : Layout) (chosen : List Join) : Graph (Band (Side p)) where
  live h := match h with | .inner _ => true | .outer s => !(enabled p chosen s)
  partner := splice (binary p) (enabled p chosen)

def socket (p : Layout) (j : NamedJoin p) (b : Bool) : Band (Side p) := .outer (joinSide p j b)

private theorem socket_owner (p : Layout) (j : NamedJoin p) (b : Bool) :
    owner p (joinSide p j b).val.1 (joinSide p j b).val.2=some (j.val,b) := owner_locate p j.val j.property b

private theorem socket_mate (p : Layout) (j : NamedJoin p) (b : Bool) :
    (binary p).mate (joinSide p j b)=joinSide p j (!b) := by
  change mate p (joinSide p j b)=_
  have code := socket_owner p j b
  unfold mate
  split
  · rename_i h; have bad := code.symm.trans h; contradiction
  · rename_i j' b' h
    obtain ⟨e,f⟩ := Prod.mk.inj (Option.some.inj (code.symm.trans h))
    exact Subtype.ext (by simp [joinSide,e,f])

private theorem socket_eq (p : Layout) (s : Side p) (j : NamedJoin p) (b : Bool) :
    s=joinSide p j b ↔ owner p s.val.1 s.val.2=some (j.val,b) :=
  ⟨fun h => h ▸ socket_owner p j b,fun h => Subtype.ext (owner_spec p s j.val b h).2.symm⟩

private theorem enabled_glued (p : Layout) (xs : List Join) (s : Side p) :
    enabled p xs s → (binary p).glued s := by
  change _ → (owner p s.val.1 s.val.2).isSome=true
  cases h : owner p s.val.1 s.val.2 <;> simp [enabled,h]

private theorem socket_glued (p : Layout) (j : NamedJoin p) (b : Bool) :
    (binary p).glued (joinSide p j b) := by change (owner p _ _).isSome=true; simp [socket_owner]

private theorem outside_socket (p : Layout) (xs : List Join) (j : NamedJoin p) (b : Bool) (k : Port) :
    (forest p xs).partner (socket p j b,k)=gate p j b k :=
  untouched_neighbor _ _ (enabled_glued p xs) _ (socket_glued p j b) k

private theorem enabled_more (p : Layout) (xs : List Join) (j : Join) :
    enabled p (j::xs)=fun s => enabled p xs s || enabled p [j] s := by
  funext s
  cases h : owner p s.val.1 s.val.2 with
  | none => simp [enabled,h]
  | some pair => obtain ⟨k,b⟩ := pair; simp [enabled,h,Bool.or_comm]

private theorem old_separate (p : Layout) (xs : List Join) (j : Join) (fresh : j∉xs) (s : Side p) :
    enabled p xs s → enabled p [j] s=false := by
  cases h : owner p s.val.1 s.val.2 with
  | none => simp [enabled,h]
  | some pair => obtain ⟨k,b⟩ := pair; simp [enabled,h]; grind

/-- Equality of live hubs and every flag partner, including the part of
other prisms not adjacent to the chosen seam. -/
theorem forest_join (p : Layout) (xs : List Join) (j : NamedJoin p) (fresh : j.val∉xs) :
    forest p (j.val::xs)=joinAt (forest p xs) (socket p j false) (socket p j true) := by
  apply Graph.ext
  · funext h
    cases h with
    | inner i => simp [forest,joinAt,socket]
    | outer s =>
      simp only [forest,joinAt,socket,Band.outer.injEq,ne_eq, socket_eq]
      cases eq : owner p s.val.1 s.val.2 with
      | none => simp [enabled,eq]
      | some pair => obtain ⟨k,b⟩ := pair; cases b <;> simp [enabled,eq, Bool.and_comm]
  · funext h
    change splice (binary p) (enabled p (j.val::xs)) h=_
    rw [enabled_more,additional_cut (binary p) _ _ (enabled_glued p xs) (enabled_glued p [j.val]) (old_separate p xs j.val fresh)]
    change bridge (binary p) (enabled p [j.val]) ((forest p xs).partner h)=_
    let q := (forest p xs).partner h
    change bridge (binary p) (enabled p [j.val]) q=
      (if q.1=socket p j false then (forest p xs).partner (socket p j true,flipPort q.2)
       else if q.1=socket p j true then (forest p xs).partner (socket p j false,flipPort q.2) else q)
    obtain ⟨b,k⟩ := q
    cases b with
    | inner s => simp [bridge,socket]
    | outer s =>
      simp only [socket,Band.outer.injEq,socket_eq]
      cases eq : owner p s.val.1 s.val.2 with
      | none => simp [bridge,enabled,eq]
      | some pair =>
        obtain ⟨i,b⟩ := pair
        by_cases same : i=j.val
        · subst i
          have here : s=joinSide p j b := (socket_eq p s j b).mpr eq
          cases b <;> simp [bridge,enabled,here,socket_owner,socket_mate]
          · exact (outside_socket p xs j true _).symm
          · exact (outside_socket p xs j false _).symm
        · simp [bridge,enabled,eq,same]

def Separated (g : Graph H) (a b : H) := ∃ cut : H → Bool, cut a≠cut b ∧
  ∀ h : H × Port, cut h.1=cut (g.partner h).1

private theorem prism_place (p : Layout) (h : Flag (Side p)) : place (prism (binary p) h).1=place h.1 := by
  obtain ⟨n,k⟩ := h; cases n <;> cases k <;> rfl

theorem disconnected_before (p : Layout) (xs : List Join) (j : NamedJoin p) (fresh : j.val∉xs) :
    Separated (forest p xs) (socket p j false) (socket p j true) := by
  refine ⟨fun b => branch j.val (place b),(separate p j.val j.val j.property j.property).mpr rfl,?_⟩
  intro h
  have src := prism_place p h
  change branch j.val (place h.1)=branch j.val (place (bridge _ _ (prism (binary p) h)).1)
  cases eq : prism (binary p) h with
  | mk q k =>
    rw [eq] at src
    rw [←src]
    cases q with
    | inner s => rfl
    | outer s =>
      cases own : owner p s.val.1 s.val.2 with
      | none => simp [bridge,enabled,own]
      | some pair =>
        obtain ⟨other,b⟩ := pair
        by_cases active : other∈xs
        · have spec := owner_spec p s other b own
          let m : NamedJoin p := ⟨other,spec.1⟩
          have here : s=joinSide p m b := Subtype.ext spec.2.symm
          have diff : j.val≠other := fun e => fresh (e ▸ active)
          have banks : branch j.val (locate p other false).1=branch j.val (locate p other true).1 :=
            Classical.byContradiction (fun ne => diff ((separate _ _ _ j.property spec.1).mp ne))
          have enabledHere : enabled p xs s=true := by simp [enabled,own,active]
          simp only [bridge,enabledHere,↓reduceIte]
          rw [here,socket_mate]
          rw [prism_place]
          cases b with | false => exact banks | true => exact banks.symm
        · simp [bridge,enabled,own,active]

end MuThree.BinaryGeometry.PrismFold
