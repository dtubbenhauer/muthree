import MuThree.BinaryGeometryPerimeters

/-! ## Applying a three-leg rule independent of the binary family

The only rule used in the fold is about deleting two live, separated
trivalent hubs with opposite colors and matching their three neighbors.
It is stated for arbitrary graphs. The base rule reads the ordinary
single-prism factors on an arbitrary disjoint union of polygon prisms.
The side coordinates and orbit inventories certify the hypotheses for the
actual binary graph. The generic rules are explicit parameters. -/
namespace MuThree.BinaryGeometry.PrismEvaluation
open BinaryRail MuThree.BinaryGeometry.Cells MuThree.BinaryGeometry.Web MuThree.BinaryGeometry.Disk
open MuThree.BinaryGeometry.Numbering MuThree.BinaryGeometry.PrismCut MuThree.BinaryGeometry.PrismTree
open MuThree.BinaryGeometry.PrismFold MuThree.BinaryGeometry.Perimeters MuThree.BinaryGeometry.PolygonPigment

/-- Present each polygon as one ordinary circular list of side indices;
every side occurs in exactly one such cycle with its indexed position. -/
structure Roster (I : Type) (c : Disk.Cells I) where
  F : Type
  cells : List F
  nodup : cells.Nodup
  excess : F → Nat
  cell : I → F
  pos : I → Nat
  hit (i : I) : cell i∈cells
  bound (i : I) : pos i<6+2*excess (cell i)
  all (f : F) (hf : f∈cells) (k : Nat) (hk : k<6+2*excess f) : ∃ i, cell i=f ∧ pos i=k
  uniq (i j : I) : cell i=cell j → pos i=pos j → i=j
  next (i : I) : cell (c.next i)=cell i ∧ pos (c.next i)=advance (6+2*excess (cell i)) (pos i)

def binaryRoster (w : List Move) : Roster _ (binary (ofWord w)) where
  F := Face
  cells := faces w
  nodup := distinct_faces w
  excess := halfExcess (ofWord w)
  cell i := i.val.1
  pos i := i.val.2
  hit i := (faces_exact w i.val.1).mpr i.property.1
  bound i := (face_size (ofWord w) i.val.1) ▸ i.property.2
  all f hf k hk := ⟨⟨(f,k),(faces_exact w f).mp hf,(face_size _ _).symm ▸ hk⟩,rfl,rfl⟩
  uniq _ _ f k := Subtype.ext (Prod.ext f k)
  next i := ⟨rfl,congrArg (fun n => advance n i.val.2) (face_size _ _)⟩

def disjointPrisms (c : Disk.Cells I) : Graph (Band I) := ⟨fun _ => true,prism c⟩

theorem forest_start (p : Layout) : forest p []=disjointPrisms (binary p) := by
  have never (s : Side p) : enabled p [] s=false := by cases h : owner p s.val.1 s.val.2 <;> simp [enabled,h]
  apply Graph.ext
  · funext h; cases h <;> simp [forest,disjointPrisms,never]
  · funext h
    change bridge _ _ (prism _ h)=prism _ h
    generalize e : prism (binary p) h=q
    obtain ⟨s,k⟩ := q
    cases s <;> simp [bridge,never]

theorem all_glued (w : List Move) (s : Side (ofWord w)) : enabled (ofWord w) (joins w) s=(binary (ofWord w)).glued s := by
  change _=(owner (ofWord w) s.val.1 s.val.2).isSome
  cases h : owner (ofWord w) s.val.1 s.val.2 with
  | none => simp [enabled,h]
  | some pair =>
    obtain ⟨j,b⟩ := pair
    simp [enabled,h,(joins_exact w j).mpr (owner_spec _ _ _ _ h).1]

theorem full_partner (w : List Move) (h : HalfEdge (Disk.Dart (binary (ofWord w)))) :
    (forest (ofWord w) (joins w)).partner (liftFlag _ h)=liftFlag _ ((sewn _).partner h) := by
  simpa only [forest,funext (all_glued w)] using prism_assembly (binary (ofWord w)) h

def bandColor (p : Layout) : Band (Side p) → Bool
  | .inner s => paint p s | .outer s => !(paint p s)

private theorem gate_color (p : Layout) (j : NamedJoin p) (b : Bool) (k : Port) :
    bandColor p (gate p j b k).1=paint p (joinSide p j b) := cut_signs p _ k

/-- The deleted hubs have opposite colors; each of the three incident
external ends on one bank has the same sign. -/
def Appropriate (g : Graph H) (a b : H) := g.live a=true ∧ g.live b=true ∧
  Separated g a b ∧ ∃ color : H → Bool, color a≠color b ∧
    (∀ k, color (g.partner (a,k)).1 = !(color a)) ∧ (∀ k, color (g.partner (b,k)).1 = !(color b))

theorem appropriate_seam (p : Layout) (js : List Join) (j : NamedJoin p) (fresh : j.val∉js) :
    Appropriate (forest p js) (socket p j false) (socket p j true) := by
  have own (b : Bool) : owner p (joinSide p j b).val.1 (joinSide p j b).val.2=some (j.val,b) := owner_locate p j.val j.property b
  have mate (b : Bool) : (binary p).mate (joinSide p j b)=joinSide p j (!b) := by
    change mate p (joinSide p j b)=_
    unfold mate; split
    · rename_i h; have bad := (own b).symm.trans h; contradiction
    · rename_i j' b' h; obtain ⟨e,f⟩ := Prod.mk.inj (Option.some.inj ((own b).symm.trans h))
      exact Subtype.ext (by simp [joinSide,e,f])
  have live (b : Bool) : (forest p js).live (socket p j b)=true := by simp [forest,socket,enabled,own,fresh]
  have outside (b : Bool) (k : Port) : (forest p js).partner (socket p j b,k)=gate p j b k := by
    apply untouched_neighbor
    · intro s; change enabled p js s → (owner p s.val.1 s.val.2).isSome=true
      cases h : owner p s.val.1 s.val.2 <;> simp [enabled,h]
    · change (owner p _ _).isSome=true; simp [own]
  refine ⟨live false,live true,disconnected_before p js j fresh,bandColor p,?_,?_,?_⟩
  · have ne := web_colors p (.inside (joinSide p j false),.across)
    have g : (binary p).glued (joinSide p j false) := by change (owner p _ _).isSome=true; simp [own]
    change paint p (joinSide p j false)≠hubColor p ((binary p).reverse (.inside (joinSide p j false))) at ne
    simp [Disk.Cells.reverse,g,mate,hubColor,cornerColor,sewn,Disk.Cells.tail] at ne
    simpa [bandColor,socket] using ne
  all_goals intro k; rw [outside,gate_color]; simp [bandColor,socket]

/-- The monicity forms of the usual disjoint-prism and three-equal-sign
tripod evaluations. `Top` is any interpretation on graphs. In the spider,
`Top g d` says that the Laurent bracket of g is monic of degree d. -/
structure TopRules where
  Top {H : Type} : Graph H → Int → Prop
  prisms {I : Type} (c : Disk.Cells I) (r : Roster I c) :
    Top (disjointPrisms c) ((r.cells.map (fun f => 6+2*r.excess f)).sum : Nat)
  join {H : Type} [DecidableEq H] (g : Graph H) (a b : H) (h : Appropriate g a b) (d : Int) :
    Top g d → Top (joinAt g a b) (d-3)

theorem prism_fold (r : TopRules) (w : List Move) (js : List Join) (nd : js.Nodup)
    (v : ∀ j∈js, (ofWord w).validJoin j) :
    r.Top (forest (ofWord w) js) (((((profile w).map (fun k => 6+2*k)).sum : Nat) : Int) - 3*(js.length:Int)) := by
  induction js with
  | nil =>
    rw [forest_start]
    simpa [profile,binaryRoster,List.map_map,Function.comp_def] using r.prisms (binary (ofWord w)) (binaryRoster w)
  | cons j js ih =>
    let m : NamedJoin (ofWord w) := ⟨j,v j (by simp)⟩
    have sep := appropriate_seam (ofWord w) js m (List.nodup_cons.mp nd).1
    have prior := ih (List.nodup_cons.mp nd).2 (fun k hm => v k (by simp [hm]))
    have result := r.join _ _ _ sep _ prior
    rw [←forest_join (ofWord w) js m (List.nodup_cons.mp nd).1] at result
    apply Eq.mp (congrArg (r.Top (forest (ofWord w) (j::js))) _) result
    simp; omega

theorem physical_core_monic (r : TopRules) (w : List Move) :
    r.Top (forest (ofWord w) (joins w)) (12+5*(w.count .A:Int)+3*(w.count .D:Int)) := by
  have result := prism_fold r w (joins w) (joins_nodup w) (fun j hj => (joins_exact w j).mp hj)
  have sum (as : List Nat) : (as.map fun k => 6+2*k).sum=6*as.length+2*as.sum := by
    induction as with | nil => simp | cons a as ih => simp [ih];omega
  have summed (xs ys : List Nat) : (xs++ys).sum=xs.sum+ys.sum := by
    induction xs with | nil => simp | cons x xs ih => simp [ih,Nat.add_assoc]
  have count (s : List Move) : s.count .A+s.count .D=s.length := by
    induction s with | nil => rfl | cons t s ih => cases t <;> simp at * <;> omega
  rw [sum,actual_profile,joins_length] at result
  simp [summed,(run_counts w).1,(run_counts w).2] at result
  apply Eq.mp (congrArg (r.Top (forest (ofWord w) (joins w))) _) result
  have := count w
  omega

end MuThree.BinaryGeometry.PrismEvaluation
