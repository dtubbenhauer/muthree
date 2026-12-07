import MuThree.BinaryDoubleSlots

/-! The interior dart atlas of all slabs is bijective with every half-edge
of the doubled binary web. The formula for `addressOf` explicitly names
the unique owner, bank, branch and sheet. -/
namespace MuThree.BinaryGeometry.DoubleAtlas
open BinaryRail Cells Disk Web Numbering Incidence MarkedCensus
open Schedule Traversal Pieces FragmentStars FragmentGraphs FoamSites MixedClosure Doubled Matching DigonLaw
open DoubleOwners DoubleWires DoubleEdges DoubleSlots

def label (p : Layout) (q : Piece) (u : SEnd) := (u.1,DoubleWires.read p q u.2)
noncomputable def physical (p : Layout) (d : Flag p) := (d.1,atom p d.2)

theorem physical_injective (p : Layout) {d e : Flag p} (h : physical p d=physical p e) : d=e := by
  have x := congrArg Prod.fst h
  have y := congrArg Prod.snd h
  exact Prod.ext x (atom_injective p y)

private theorem named (p : Layout) (d : Hub p) : validName p (Sectors.stored p d).1 := by
  rw [HubCoordinates.stored_code]
  cases h : (HubCoordinates.code p d).1 with
  | inl k => exact k.property
  | inr j => exact j.property

theorem marked_slot (p : Layout) (q : Piece) (ok : admissible p q) (v : Nat) (k : FreeKey)
    (entry : (vertices p q)[v]?=some k) :
    v∈marks (kind q) ↔ keyMark k=true := by
  have table := congrArg (fun vs => vs[v]?) (same_stars p q ok)
  simp only [List.getElem?_map,entry,Option.map_some] at table
  cases row : (rows (kind q))[v]? with
  | none => rw [row] at table;contradiction
  | some r =>
    rw [row] at table
    have mark : keyMark k=r.1 := congrArg Prod.fst (Option.some.inj table)
    rw [mark]
    constructor
    · intro h
      obtain ⟨⟨t,i⟩,hit,eq⟩ := List.mem_map.mp h
      obtain ⟨index,on⟩ := List.mem_filter.mp hit
      change i=v at eq
      subst i
      have e := List.mem_zipIdx_iff_getElem?.mp index
      change (rows (kind q))[v]?=some t at e
      rw [row] at e
      exact (Option.some.inj e) ▸ on
    · intro on
      exact List.mem_map.mpr ⟨(r,v),List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr row,on⟩,rfl⟩

private def bundle (p : Layout) : (n : Name) → validName p n → Edge p
  | .free k,h => .inl ⟨k,h⟩ | .chord j,h => .inr ⟨j,h⟩

private theorem forget_bundle (p : Layout) (n : Name) (v : validName p n) : forget (bundle p n v)=n := by cases n <;> rfl

def locateAtom (p : Layout) (s : Bool) : Atom→Piece×SEnd
  | .hub n b k => let a := ownsEdge p n; (a.1,s,.hub a.2 b k)
  | .corner k b t => let a := ownsCorner p k; (a.1,s,.corner a.2 b t)

noncomputable def addressOf (p : Layout) (d : Flag p) := locateAtom p d.1 (atom p d.2)

theorem homes (p : Layout) (d : Flag p) :
    let a := addressOf p d
    admissible p a.1 ∧ a.2∈ends (kind a.1) ∧ body a.2=true ∧ label p a.1 a.2=physical p d := by
  rcases d with ⟨s,d⟩
  cases d with
  | core h =>
    rcases h with ⟨v,k⟩
    let name := (Sectors.stored p v).1
    let bank := (Sectors.stored p v).2
    have owned := edge_home p name (named p v)
    rcases loc : ownsEdge p name with ⟨q,i⟩
    rw [loc] at owned
    obtain ⟨valid,inc,eq⟩ := owned
    have home : addressOf p (s,.core (v,k))=(q,s,FragmentGraphs.End.hub i bank k) := by
      change (locateAtom p s (.hub name bank k))=_
      simp only [locateAtom,loc]
    rw [home]
    refine ⟨valid,?_,rfl,?_⟩
    · cases s <;> cases bank <;> cases k <;> simp [ends,live,inc,ports]
    · simp [label,physical,atom,DoubleWires.read,eq,name,bank]
  | inserted l t =>
    rcases l with ⟨x,b⟩
    let k := PhysicalMinimal.nameOf p x.val
    have hmk : keyMark k.val=true := by rw [←marks_key,PhysicalMinimal.named_inverse];exact x.property
    have owned := corner_home p k.val k.property
    rcases loc : ownsCorner p k.val with ⟨q,i⟩
    rw [loc] at owned
    obtain ⟨valid,inc⟩ := owned
    have mk := (marked_slot p q valid i k.val inc).mpr hmk
    have home : addressOf p (s,.inserted (x,b) t)=(q,s,FragmentGraphs.End.corner i (fromEnd b) t) := by
      change (locateAtom p s (.corner k.val (fromEnd b) t))=_
      simp only [locateAtom,loc]
    rw [home]
    refine ⟨valid,?_,rfl,?_⟩
    · cases s <;> cases b <;> cases t <;> simp [ends,live,branches,mk,fromEnd]
    · simp [label,physical,atom,DoubleWires.read,inc,k]

private theorem address_live (q : Kind) {a : SEnd} (h : a∈ends q) : a.2∈live q := by
  obtain ⟨b,_,m⟩ := List.mem_flatMap.mp h
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp m;exact hu

theorem inverse (p : Layout) (q : Piece) (ok : admissible p q) (a : SEnd) (hit : a∈ends (kind q))
    (inside : body a=true) :
    ∃ d : Flag p, physical p d=label p q a ∧ addressOf p d=(q,a) := by
  have hv := address_live _ hit
  rcases a with ⟨s,a⟩
  cases a with
  | port east row => cases east <;> contradiction
  | hub i b k =>
    have mem : i∈owns (kind q) := by
      simp [live] at hv
      grind
    obtain ⟨vn,coord⟩ := edge_inverse p q ok i mem
    let n := rename p q i
    let e := bundle p n vn
    have nmem : forget e=n := forget_bundle p n _
    let v := HubCoordinates.decode p e b
    have st : Sectors.stored p v=(n,b) := by simp [v,HubCoordinates.stored_code,HubCoordinates.code_decode,nmem]
    exact ⟨(s,.core (v,k)),by simp [physical,label,atom,DoubleWires.read,st,n],by simp [addressOf,atom,st,locateAtom,show ownsEdge p n=(q,i) from coord]⟩
  | corner i b t =>
    have mem : i∈marks (kind q) := by simp [live] at hv;grind
    obtain ⟨⟨r,j⟩,hr,eq⟩ := List.mem_map.mp mem
    change j=i at eq
    subst j
    have atRow := List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp hr).1
    change (rows (kind q))[i]?=some r at atRow
    have table := congrArg (fun a=>a[i]?) (same_stars p q ok)
    simp only [List.getElem?_map,atRow,Option.map_some] at table
    cases ent : (vertices p q)[i]? with
    | none => rw [ent] at table;contradiction
    | some k =>
      obtain ⟨v,coord⟩ := corner_inverse p q ok i k ent
      let key : NamedFree p := ⟨k,v⟩
      have mk := (marked_slot p q ok i k ent).mp (List.mem_map.mpr ⟨(r,i),hr,rfl⟩)
      let x : MarkedCorner p := ⟨exposedKey p key,(marks_key p key).trans mk⟩
      have name : (PhysicalMinimal.nameOf p x.val).val=k := congrArg Subtype.val (PhysicalMinimal.name_exposed p key)
      have side : fromEnd (asEnd b)=b := by cases b <;> rfl
      exact ⟨(s,.inserted (x,asEnd b) t),by simp [physical,label,atom,DoubleWires.read,ent,name,side],by simp [addressOf,atom,name,side,locateAtom,coord]⟩

end MuThree.BinaryGeometry.DoubleAtlas
