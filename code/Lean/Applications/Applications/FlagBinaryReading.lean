import Applications.FlagThetaCuts

/-! Executable enumeration of every dart of a binary disk. The clockwise
leg list is identified with the cycle of the actual exterior permutation. -/
namespace MuThree.Application.FlagBinaryReading
open FlagDiskDrawing FlagPhysicalBoundary MuThree.BinaryGeometry BinaryRail
open Cells Disk Matching MixedClosure WebFaces Perimeters

private def sides (w : List Move) : List (Side (ofWord w)) :=
  (faces w).attach.flatMap (fun f=>(List.finRange ((ofWord w).size f.val)).map
    (fun i=>⟨(f.val,i.val),(faces_exact w f.val).mp f.property,i.isLt⟩))

private theorem allSides (w : List Move) (s : Side (ofWord w)) : s∈sides w := by
  obtain ⟨⟨f,i⟩,hf,hi⟩:=s
  refine List.mem_flatMap.mpr ⟨⟨f,(faces_exact w f).mpr hf⟩,List.mem_attach _ _,?_⟩
  exact List.mem_map.mpr ⟨⟨i,hi⟩,List.mem_finRange _,rfl⟩

private def expose (w : List Move) (s : Side (ofWord w)) : Option (Rim w) :=
  if h:(Cells.binary (ofWord w)).glued s=false then some ⟨s,h⟩ else none

def boundary (w : List Move) := (sides w).filterMap (expose w)
private theorem allBoundary (w : List Move) (x : Rim w) : x∈boundary w := by
  exact List.mem_filterMap.mpr ⟨x.val,allSides _ _,by simp [expose,x.property]⟩

private theorem distinctSides (w : List Move) : (sides w).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro f _
    apply (List.nodup_finRange _).map
    intro i j h
    exact Fin.ext (congrArg (fun x : Side (ofWord w)=>x.val.2) h)
  · apply (distinct_faces w).attach.imp
    intro f g neq d a b
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp a
    obtain ⟨j,_,eq⟩:=List.mem_map.mp b
    exact neq (Subtype.ext (congrArg (fun x : Side (ofWord w)=>x.val.1) eq.symm))

private theorem distinctBoundary (w : List Move) : (boundary w).Nodup := by
  refine (distinctSides w).filterMap ?_
  intro a b x ha hb
  have recover {a} (h : x∈expose w a) : a=x.val := by
    unfold expose at h
    split at h
    · exact congrArg Subtype.val (Option.some.inj h)
    · contradiction
  exact (recover ha).trans (recover hb).symm

/-- A clockwise walk beginning at precisely the exposed side used in the
paper's normalized coordinate system. -/
def walk (w : List Move) (x : Rim w) :=
  List.iterate (Cells.binary (ofWord w)).rimNext x (boundary w).length

theorem walk_eq (w : List Move) (x : Rim w) : boundaryWalk w x=walk w x := by
  classical
  letI:=Fintype.ofList (FoamSites.cornerRoster w).items (FoamSites.cornerRoster w).full
  have equal : (boundaryWalk w x).toFinset=(boundary w).toFinset:=by
    ext y;simp [allBoundary w y,(boundaryRoster w x).2 y]
  have size : (boundaryWalk w x).length=(boundary w).toFinset.card := by
    rw [←equal,List.toFinset_card_of_nodup (boundaryRoster w x).1]
  rw [List.toFinset_card_of_nodup (distinctBoundary w)] at size
  unfold boundaryWalk at size ⊢
  split_ifs at size ⊢ with h
  · simpa [Equiv.Perm.toList,walk,rim] using
      congrArg (List.iterate (rim w) x) ((Equiv.Perm.length_toList (rim w) x).symm.trans size)
  · simp only [List.length_singleton] at size
    simp [walk,←size,List.iterate]

private def markedList (w : List Move) : List (Rim w) → List (MarkedCorner (ofWord w))
  | []=>[]
  | d::ds=>if h:Marked.marks (ofWord w) d then ⟨d,h⟩::markedList w ds else markedList w ds

private theorem markedList_eq (w : List Move) (ds : List (Rim w)) : markedList w ds=ds.filterMap (mark? w) := by
  induction ds with
  | nil=>rfl
  | cons d ds ih=>
    cases h:Marked.marks (ofWord w) d <;> simp [markedList,mark?,h,ih]

def marked (w : List Move) := markedList w (walk w (rimStart w))
private def makeLegs {p : Layout} : List (MarkedCorner p) → List (Leg p)
  | []=>[]
  | d::ds=>(d,End.right)::(d,End.left)::makeLegs ds

private theorem makeLegs_eq {p : Layout} (ds : List (MarkedCorner p)) :
    makeLegs ds=ds.flatMap (fun c=>[(c,End.right),(c,End.left)]) := by
  induction ds with
  | nil=>rfl
  | cons d ds ih=>simp [makeLegs,ih]

def outer (w : List Move) := makeLegs (marked w)

theorem outer_eq (w : List Move) : FlagDiskDrawing.legs w=outer w := by
  simp only [FlagDiskDrawing.legs,markedWalk,walk_eq,outer,marked,makeLegs_eq,markedList_eq]

def signs (w : List Move) := (outer w).map (fun l=>Planar.openColor (ofWord w) (.leaf l))

private def hub (w : List Move) := (sides w).map (Disk.Dart.inside (c:=Cells.binary (ofWord w))) ++ (boundary w).map Disk.Dart.rim
private theorem allHub (w : List Move) (d : Disk.Dart (Cells.binary (ofWord w))) : d∈hub w := by
  cases d with
  | inside i=> exact List.mem_append_left _ (List.mem_map.mpr ⟨i,allSides _ _,rfl⟩)
  | rim x=> exact List.mem_append_right _ (List.mem_map.mpr ⟨x,allBoundary _ _,rfl⟩)

private theorem allLegs (w : List Move) (l : Leg (ofWord w)) : l∈outer w := by
  rcases l with ⟨a,b⟩
  have h : a∈marked w := by
    unfold marked
    rw [markedList_eq]
    rw [←walk_eq]
    exact List.mem_filterMap.mpr ⟨a.val,(boundaryRoster w _).2 _,by simp [mark?,a.property]⟩
  unfold outer
  rw [makeLegs_eq]
  cases b <;> exact List.mem_flatMap.mpr ⟨a,h,by simp⟩

deriving instance DecidableEq for MuThree.BinaryGeometry.Disk.Dart
deriving instance DecidableEq for MixedFlag

def darts (w : List Move) : List (FlagDiskDrawing.Dart w) :=
  ((hub w).flatMap fun d=>(Web.star d).map fun a=>Sum.inl (MixedFlag.core a)) ++
  ((outer w).flatMap fun l=>[Sum.inl (.inserted l .exterior),Sum.inl (.inserted l .middle),
    Sum.inl (.inserted l .pendant),Sum.inr l])

theorem allDarts (w : List Move) (d : FlagDiskDrawing.Dart w) : d∈darts w := by
  rcases d with (a|a)|l
  · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨a.1,allHub _ _,List.mem_map.mpr
      ⟨a,((Web.star_trivalent a.1).2.2 a).mpr rfl,rfl⟩⟩)
  · rename_i b;cases b <;> exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,allLegs _ _,by simp⟩)
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,allLegs _ _,by simp⟩)

def first (w : List Move) : FlagDiskDrawing.Dart w:=.inl (.core (.rim (rimStart w),.forward))
def sector (w : List Move) (j : ℕ) : FlagDiskDrawing.Dart w :=
  (((outer w)[j%(outer w).length]?).map (fun l=>Sum.inl (MixedFlag.inserted l .pendant))).getD (first w)

theorem sector_eq (w : List Move) (j : ℕ) : (FlagDiskDrawing.binary w).sector j=face (binaryRibbon w) (sector w j) := by
  change face (binaryRibbon w) _=_
  simp [sector,first,outer_eq]

def address (w : List Move) (d : FlagDiskDrawing.Dart w) := (darts w).idxOf d

def data (w : List Move) :=
  let r:=binaryRibbon w
  ((darts w).map (fun d=>address w (r.edge d)),(darts w).map (fun d=>address w (FlagRibbonDistances.next r d)),
    (List.range (outer w).length).map (fun j=>address w (sector w j)),signs w)

/-- Each row contains a face representative, its forward distance in the
face walk, its dual distance, and a dart witnessing descent by one. -/
structure Hints where
  representative : Array ℕ
  forward : Array ℕ
  potential : Array ℕ
  descending : Array ℕ

open FlagRibbonDistances
private instance dartDec (w : List Move) : DecidableEq (FlagDiskDrawing.Dart w) := by
  intro a b
  cases a with
  | inl x=>cases b with
    | inl y=>exact decidable_of_iff (x=y) ⟨congrArg Sum.inl,Sum.inl.inj⟩
    | inr y=>exact isFalse (by simp)
  | inr x=>cases b with
    | inl y=>exact isFalse (by simp)
    | inr y=>exact decidable_of_iff (x=y) ⟨congrArg Sum.inr,Sum.inr.inj⟩

variable {w : List Move}
private def lookup (ws : Array ℕ) (d : Dart w) := ws[address w d]?.getD 0
private def atDart (ws : Array ℕ) (d : Dart w) := ((darts w)[lookup ws d]?).getD (first w)

def heightOf (H : Hints) (d : Dart w) := lookup H.potential d

def inspect (H : Hints) (s d : Dart w) (bound : ℕ) : Bool :=
  let B:=binaryRibbon w
  let z:=atDart H.descending d
  let k:=atDart H.representative
  let step:=lookup H.forward d
  let h:=heightOf H
  decide (step<bound ∧ (FlagRibbonDistances.next B)^[step] d=k d ∧
    h d=h (FlagRibbonDistances.next B d) ∧ h (B.edge d)≤h d+1 ∧ h d≤h (B.edge d)+1 ∧
    (h d=0 → k d=k s) ∧ (0<h d → k z=k d ∧ h (B.edge z)+1=h d))

theorem certified {s : Dart w} (H : Hints) {bound : ℕ} (root : heightOf H s=0)
    (ok : (darts w).all (fun d=>inspect H s d bound)=true) :
    Certificate (binaryRibbon w) s (heightOf H) (atDart H.representative) bound := by
  have row (d) := of_decide_eq_true (List.all_eq_true.mp ok d (allDarts w d))
  exact ⟨fun d=>⟨⟨_,(row d).1⟩,(row d).2.1⟩,fun d=>(row d).2.2.1,
    fun d=>⟨(row d).2.2.2.1,(row d).2.2.2.2.1⟩,root,fun d=>(row d).2.2.2.2.2.1,
    fun d h=>⟨_,(row d).2.2.2.2.2.2 h⟩⟩

/-- The physical sector distances read in either orientation of the disk. -/
def reading (w : List Move) (index : ℕ→ℕ) : FlagPhysicalFamily.DualDrawing :=
  ⟨Region (binaryRibbon w),FlagDiskDrawing.dual (binaryRibbon w),fun j=>face (binaryRibbon w) (sector w (index j))⟩

theorem actual (w : List Move) (index : ℕ→ℕ) (j : ℕ) :
    (reading w index).sector j=(FlagDiskDrawing.binary w).sector (index j) := (sector_eq w _).symm

theorem distances (index : ℕ→ℕ) (j : ℕ) (H : Hints) (C : Certificate (binaryRibbon w) (sector w (index 0)) (heightOf H)
    (atDart H.representative) bound) :
    (reading w index).distance j=heightOf H (sector w (index j)) :=
  distance C (sector w (index j))

theorem read_checked (index : ℕ→ℕ) (H : Hints) (bound : ℕ)
    (root : heightOf H (sector w (index 0))=0)
    (ok : (darts w).all (fun d=>inspect H (sector w (index 0)) d bound)=true) (j : ℕ) :
    (reading w index).distance j=heightOf H (sector w (index j)) :=
  distances index j H (certified H root ok)

end MuThree.Application.FlagBinaryReading
