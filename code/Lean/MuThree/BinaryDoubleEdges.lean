import MuThree.BinaryDoubleOwners

/-! Every nontransparent connection in the local reflected graphs is a
literal physical edge in the mirror double. The following proofs read its
two half-edges back in the computed cyclic order at a polygon corner. -/
namespace MuThree.BinaryGeometry.DoubleEdges
open BinaryRail Cells Disk Web Numbering Incidence MarkedCensus
open Schedule Traversal Pieces FragmentStars FragmentGraphs FoamSites MixedClosure Doubled Matching DigonLaw
open DoubleOwners DoubleWires Sectors

abbrev Pair := Atom×Atom

def cornerPair (a b : Signed) : Pair := (.hub a.1 a.2 .backward,.hub b.1 (!b.2) .forward)

def rowLinks (v : FreeKey) (r : Row Name) : List Pair :=
  match r.2 with
  | [] => []
  | x::xs =>
    let inner := ((x::xs).zip xs).map (fun (a,b) => cornerPair a b)
    let last := xs.getLast?.getD x
    if r.1 then inner ++ [
      (.hub last.1 last.2 .backward,.corner v false .exterior),
      (.hub x.1 (!x.2) .forward,.corner v true .exterior),
      (.corner v false .middle,.corner v true .middle)]
    else inner ++ [cornerPair last x]

def realize (p : Layout) (s : Bool) (u : Pair) := ∃ a b : MixedFlag p,
  atom p a=u.1 ∧ atom p b=u.2 ∧ partner p (s,a)=(s,b)

def rawRead (p : Layout) (q : Piece) (t : Link) : Pair := (read p q t.1,read p q t.2)

theorem corner_rows (p : Layout) (q : Piece) :
    (((rows (kind q)).zipIdx.flatMap (fun (row,v) => cornerLinks v row)).map (rawRead p q))=
    ((rows (kind q)).zipIdx.flatMap fun (row,v) =>
      rowLinks ((vertices p q)[v]?.getD (.cap false 0)) (mapRow (rename p q) row)) := by
  cases q with
  | left | right => rfl
  | move t => cases t <;> rfl

theorem point_edge (p : Layout) (s : Bool) (u v : Hub p)
    (h : partner p (s,.core (u,.backward))=(s,.core ((sewn _).reverse v,.forward))) :
    realize p s (cornerPair (stored p u) (stored p v)) := by
  refine ⟨.core (u,.backward),.core ((sewn _).reverse v,.forward),rfl,?_,h⟩
  simp [atom,reversed,cornerPair,invert]

private theorem core_back (p : Layout) (s : Bool) (x : Exposed (binary p)) (a b : Hub p)
    (h : (a,b)∈DoubleLinks.successive (around p x)) :
    realize p s (cornerPair (stored p a) (stored p b)) :=
  point_edge p s a b (DoubleLinks.adjacent _ _ _ _ _ h)

private theorem ordinary (p : Layout) (s : Bool) (x : Exposed (binary p)) (h : Marked.marks p x=false) :
    realize p s (cornerPair (stored p (DoubleLinks.lastHub x)) (stored p (DoubleLinks.firstHub x))) :=
  point_edge p s _ _ (DoubleLinks.ordinary_wrap p s x h)

private theorem marked (p : Layout) (s : Bool) (y : MarkedCorner p) :
    let v := (PhysicalMinimal.nameOf p y.val).val
    let a := stored p (DoubleLinks.lastHub y.val)
    let b := stored p (DoubleLinks.firstHub y.val)
    realize p s (.hub a.1 a.2 .backward,.corner v false .exterior) ∧
    realize p s (.hub b.1 (!b.2) .forward,.corner v true .exterior) ∧
    realize p s (.corner v false .middle,.corner v true .middle) := by
  obtain ⟨left,right,mid,_⟩ := DoubleLinks.marked_wrap p s y
  refine ⟨⟨_,_,rfl,rfl,left⟩,⟨_,_,?_,rfl,right⟩,⟨_,_,rfl,rfl,mid⟩⟩
  simp [atom,reversed,invert]

theorem physical_rows (p : Layout) (s : Bool) (x : Exposed (binary p)) :
    ∀ u∈ rowLinks (PhysicalMinimal.nameOf p x).val
      (Marked.marks p x,(around p x).map (stored p)), realize p s u := by
  let a := DoubleLinks.firstHub x
  let b := DoubleLinks.lastHub x
  let c : Hub p := Disk.Dart.inside ((binary p).mate ((binary p).prev x.val))
  by_cases g : (binary p).glued ((binary p).prev x.val)
  · have rr : around p x=[a,c,b] := by simp [around,g,a,b,c,DoubleLinks.firstHub,DoubleLinks.lastHub]
    have ac := core_back p s x a c (by simp [rr,DoubleLinks.successive])
    have cb := core_back p s x c b (by simp [rr,DoubleLinks.successive])
    rw [rr]
    cases mk : Marked.marks p x
    · have ba := ordinary p s x mk
      simpa [rowLinks,a,b] using And.intro ac (And.intro cb ba)
    · have mm := marked p s ⟨x,mk⟩
      simpa [rowLinks,a,b] using And.intro ac (And.intro cb mm)
  · have rr : around p x=[a,b] := by simp [around,g,a,b,DoubleLinks.firstHub,DoubleLinks.lastHub]
    have ab := core_back p s x a b (by simp [rr,DoubleLinks.successive])
    rw [rr]
    cases mk : Marked.marks p x
    · have ba := ordinary p s x mk
      simpa [rowLinks,a,b] using And.intro ab ba
    · have mm := marked p s ⟨x,mk⟩
      simpa [rowLinks,a,b] using And.intro ab mm

theorem local_rows (p : Layout) (q : Piece) (ok : admissible p q) (s : Bool) (u : Pair)
    (hit : u∈((rows (kind q)).zipIdx.flatMap (fun (row,v)=>cornerLinks v row)).map (rawRead p q)) :
    realize p s u := by
  rw [corner_rows] at hit
  obtain ⟨⟨row,k⟩,addr,part⟩ := List.mem_flatMap.mp hit
  have rowval : (rows (kind q))[k]?=some row := List.mem_zipIdx_iff_getElem?.mp addr
  have table := congrArg (fun vs => vs[k]?) (same_stars p q ok)
  simp only [List.getElem?_map,rowval,Option.map_some] at table
  cases eqn : (vertices p q)[k]? with
  | none => rw [eqn] at table;contradiction
  | some key =>
    simp only [eqn,Option.map_some,Option.some.injEq] at table
    let v : NamedFree p := ⟨key,(corner_inverse p q ok k key eqn).1⟩
    let x := exposedKey p v
    have name : PhysicalMinimal.nameOf p x=v := PhysicalMinimal.name_exposed p v
    have rowEq : (Marked.marks p x,(around p x).map (stored p))=mapRow (rename p q) row := by
      rw [physical_star,name,marks_key];exact table
    apply physical_rows p s x
    rw [rowEq,name]
    simpa [eqn,v] using part

private def asEdge (p : Layout) : (n : Name)→validName p n→Edge p
  | .free k,h => .inl ⟨k,h⟩ | .chord j,h => .inr ⟨j,h⟩

private theorem asEdge_name (p : Layout) (n : Name) (h : validName p n) : forget (asEdge p n h)=n := by cases n <;> rfl

theorem across (p : Layout) (s : Bool) (n : Name) (h : validName p n) :
    realize p s (.hub n false .across,.hub n true .across) := by
  let d := HubCoordinates.decode p (asEdge p n h) false
  have a : stored p d=(n,false) := by simp [d,HubCoordinates.stored_code,HubCoordinates.code_decode,asEdge_name]
  refine ⟨.core (d,.across),.core ((sewn _).reverse d,.across),?_,?_,DoubleLinks.opposite_edge p s d⟩
  · simp [atom,a]
  · simp [atom,reversed,a,invert]

/-- A raw link is either a physical edge between the supplied dart names
or a continuation stub. All deductions concern the actual edge involution. -/
theorem all_links (p : Layout) (q : Piece) (ok : admissible p q) (s : Bool)
    (x y : FragmentGraphs.End) (h : (x,y)∈links (kind q)) :
    realize p s (read p q x,read p q y) ∨ read p q x=read p q y := by
  rcases List.mem_append.mp h with h|h
  · left
    rcases List.mem_append.mp h with h|h
    · obtain ⟨i,owned,u⟩ := List.mem_map.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj u
      exact across p s _ (edge_inverse p q ok i owned).1
    · apply local_rows p q ok s
      exact List.mem_map.mpr ⟨(x,y),h,rfl⟩
  · exact Or.inr (straight p q x y h)

end MuThree.BinaryGeometry.DoubleEdges
