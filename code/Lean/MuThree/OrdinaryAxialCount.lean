import MuThree.OrdinaryAxialQuotas

namespace MuThree.Ladder.Axial
open Graph

abbrev Arrows (n : Nat) := {e : Edge // edgeValid n e}→Bool

instance validDec (n : Nat) (e : Edge) : Decidable (edgeValid n e) := by
  cases e <;> unfold edgeValid <;> infer_instance

def extend {n : Nat} (f : Arrows n) (e : Edge) := if h : edgeValid n e then f ⟨e,h⟩ else false

def toArrows {ds : List Bool} (v : Diagram ds) : Arrows (ds.length+3) :=
  fun e=>expand (ds.length+3 : Nat) (unpack v) e.1

def fromArrows (ds : List Bool) (f : Arrows (ds.length+3)) := pack ds (contract (ds.length+3 : Nat) (extend f))

private theorem valid_first {n : Nat} (big : 3≤n) (l : Lane) (v : laneValid n l) :
    edgeValid n (firstStep n l).1 := by
  obtain ⟨_,h⟩ := starts_for_path
  exact ((pieces_partition big l v _).mp (by rw [h];exact List.mem_cons_self)).1
where
  starts_for_path : ∃t, pieces n l=firstStep n l::t := by cases l <;> exact ⟨_,rfl⟩

theorem from_to {ds : List Bool} (d : Diagram ds) : fromArrows ds (toArrows d)=d := by
  rw [←pack_unpack d]
  apply pack_eq_of_agree
  intro l valid
  have h := (contracted_expansion (n:=ds.length+3) (by omega) (unpack (pack ds (unpack d))) l valid).1
  simp only [pack_unpack] at h ⊢
  change (extend (toArrows d) (firstStep _ l).1 == (firstStep _ l).2)=_
  rw [extend,dif_pos (valid_first (n:=ds.length+3) (by omega) l valid)]
  exact h

def Fitting (l : Bool) (ds : List Bool) (r : Bool) (f : Arrows (ds.length+3)) :=
  (∀p, laneValid (ds.length+3 : Nat) p → Bivalent (extend f) (pieces (ds.length+3 : Nat) p)) ∧ trivalent (extend f) l ds r

private theorem route_agree {n : Nat} (big : 3≤n) {f g : Edge→Bool}
    (h : ∀ e, edgeValid n e → f e=g e) (l : Lane) (v : laneValid n l) :
    Bivalent f (pieces n l) ↔ Bivalent g (pieces n l) := by
  have compare (xs : List Step) (good : ∀s∈xs,edgeValid n s.1) : Bivalent f xs ↔ Bivalent g xs := by
    cases xs with
    | nil => rfl
    | cons t rest =>
      rw [bivalent_constant,bivalent_constant]
      simp only [adjusted,h _ (good _ List.mem_cons_self)]
      exact forall_congr' (fun u=>forall_congr' (fun hu=>by rw [h u.1 (good _ (List.mem_cons_of_mem _ hu))]))
  exact compare _ (fun s hs=>((pieces_partition big l v s).mp hs).1)

theorem fit_to {l r : Bool} {ds : List Bool} (d : Diagram ds) :
    Fitting l ds r (toArrows d) ↔ Legal l r ds d := by
  let n := ds.length+3
  have h (e) (v : edgeValid n e) : extend (toArrows d) e=expand n (unpack d) e := by simp [extend,v,toArrows,n] at *
  have tail := trivalent_agree (l:=l) (r:=r) (ds:=ds) h
  rw [trivalent_packed,pack_unpack] at tail
  have head (p) (v : laneValid n p) := (route_agree (by omega : 3≤n) h p v).mpr ((contracted_expansion (by omega : 3≤n) (unpack d) p v).2)
  exact ⟨fun h=>tail.mp h.2,fun y=>⟨head,tail.mpr y⟩⟩

theorem to_from {l r : Bool} {ds : List Bool} {f : Arrows (ds.length+3)} (fit : Fitting l ds r f) :
    toArrows (fromArrows ds f)=f := by
  funext e
  let n := ds.length+3
  have ok := owner_valid (n:=n) (by omega) e.1 e.2
  change (unpack (pack ds (contract n (extend f))) (owner n e.1) == positive n e.1)=_
  rw [unpack_pack ds _ _ ok]
  simpa [expand,extend,e.2] using expand_contract (n:=n) (by omega) (extend f) fit.1 e.1 e.2

def roster (l : Bool) (ds : List Bool) (r : Bool) : List (Arrows (ds.length+3)) :=
  (orientations l ds r).map toArrows

/-- Uniform orientation count on the individual edges between the axially
defined selected honeycomb faces, for every marking and n≥3 flowers.
The roster is complete and contains no repetitions. -/
theorem fitting_count (l : Bool) (ds : List Bool) (r : Bool) :
    (∀f, f∈roster l ds r ↔ Fitting l ds r f) ∧ (roster l ds r).Nodup ∧
      (roster l ds r).length=value l ds r := by
  have inj {a b : Diagram ds} (eq : toArrows a=toArrows b) : a=b := by
    simpa only [from_to] using congrArg (fromArrows ds) eq
  refine ⟨?_,List.pairwise_map.mpr ((unique l r ds).imp (fun ne eq=>ne (inj eq))),?_⟩
  · intro f
    constructor
    · intro h
      obtain ⟨d,ok,rfl⟩ := List.mem_map.mp h
      exact (fit_to d).mpr ((complete _ _ _ _).mp ok)
    · intro h
      have eq := to_from h
      exact List.mem_map.mpr ⟨fromArrows ds f,(complete _ _ _ _).mpr ((fit_to _).mp (by rwa [eq])),eq⟩
  · simpa [roster] using transfer_count l r ds

end MuThree.Ladder.Axial
