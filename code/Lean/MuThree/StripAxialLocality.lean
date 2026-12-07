import MuThree.StripAxialGraph

/-! Global axial occupancy and the clipping operation for the reflection
double. A chain with m marks has centers 0 through m. The middle slot i
may be either end. Coordinates in each cut are normalized by (18 i,0). -/
set_option Elab.async false
namespace MuThree.StripAxial
open MuThree.StripChainGeometry

def chartAt (ms : List Bool) (i : Nat) : Chart :=
  ⟨if i=0 then none else ms[i-1]?, ms[i]?⟩
def globalCenterPresent (ms : List Bool) (i : Nat) (t : Int) :=
  decide (0≤(i:Int)+t ∧ (i:Int)+t≤ms.length)
def relativeCenters (ms : List Bool) (i : Nat) : List Int :=
  [-1,0,1].filter (globalCenterPresent ms i)
def croppedTiles (ms : List Bool) (i : Nat) : List P :=
  ((relativeCenters ms i).flatMap (fun t=>offsets.map (translate t))).eraseDups
def markAt (ms : List Bool) (i : Nat) (t : Int) : Option P := do
  let k:=(i:Int)+t
  if k<0 then none else
    let b←ms[k.toNat]?
    return joinTile t b
def croppedMarks (ms : List Bool) (i : Nat) : List P :=
  [(-1:Int),0].filterMap (markAt ms i)

theorem slot_status (ms : List Bool) (i : Nat) (hi : i≤ms.length) :
    (chartAt ms i).west.isSome=decide (0<i) ∧
    (chartAt ms i).east.isSome=decide (i<ms.length) := by
  cases i with
  | zero=>
    simp only [chartAt,if_true,Option.isSome_none,decide_false,Nat.lt_irrefl,true_and]
    by_cases h:0<ms.length
    · simp [List.getElem?_eq_getElem h,h]
    · simp [List.getElem?_eq_none (by omega : ms.length≤0),h]
  | succ i=>
    have h:i<ms.length:=by omega
    simp only [chartAt,Nat.succ_ne_zero,if_false,Nat.succ_sub_one,List.getElem?_eq_getElem h,Option.isSome_some,Nat.zero_lt_succ,decide_true,true_and]
    by_cases e:i+1<ms.length
    · simp [List.getElem?_eq_getElem e,e]
    · simp [List.getElem?_eq_none (by omega : ms.length≤i+1),e]

theorem cut_limits (ms : List Bool) (i : Nat) (hi : i≤ms.length) (p : P) :
    inSlab (chartAt ms i) p=true ↔
    (i=0 ∨ -11<p.1) ∧ (i=ms.length ∨ p.1<7) := by
  have ⟨a,b⟩:=slot_status ms i hi
  simp only [inSlab,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  have some_none (x : Option Bool) : x.isNone=(!x.isSome) := by cases x <;> rfl
  rw [some_none,some_none,a,b]
  simp only [Bool.not_eq_true',decide_eq_false_iff_not]
  omega

private theorem center_test (ms : List Bool) (i : Nat) (hi : i≤ms.length) (t : Int)
    (ht:t∈[(-1:Int),0,1]) :
    globalCenterPresent ms i t=centerPresent (chartAt ms i) t := by
  have ⟨w,e⟩:=slot_status ms i hi
  simp at ht
  rcases ht with rfl|rfl|rfl <;> apply Bool.eq_iff_iff.mpr <;>
    simp [globalCenterPresent,centerPresent,w,e] <;> omega

theorem cropped_tiles (ms : List Bool) (i : Nat) (hi:i≤ms.length) :
    croppedTiles ms i=tiles (chartAt ms i) := by
  have eq:relativeCenters ms i=([-1,0,1]:List Int).filter (centerPresent (chartAt ms i)) := by
    unfold relativeCenters
    apply List.filter_congr
    exact center_test ms i hi
  rw [croppedTiles,eq,tiles]

theorem cropped_marks (ms : List Bool) (i : Nat) : croppedMarks ms i=marks (chartAt ms i) := by
  cases i with
  | zero=>cases h:ms[0]? <;> simp [croppedMarks,markAt,marks,chartAt,h]
  | succ i=>
    have west:(i:Int)+1+(-1)=(i:Int):=by omega
    cases a:ms[i]? <;> cases b:ms[i+1]? <;>
      simp [croppedMarks,List.filterMap_cons,markAt,marks,chartAt,west,a,b,show ¬(i:Int)+1<0 by omega]

private def listedTiles (c : Chart) :=
  ([-1,0,1].filter (centerPresent c)).flatMap (fun t=>offsets.map (translate t))
private theorem covers (w e : Option Bool) :
    (listedTiles ⟨w,e⟩).all (fun p=>(tiles ⟨w,e⟩).contains p)=true ∧
    (tiles ⟨w,e⟩).all (fun p=>(listedTiles ⟨w,e⟩).contains p)=true := by
  cases w with
  | none=>cases e with | none=>decide | some b=>cases b <;> decide
  | some a=>cases a <;> cases e with | none=>decide | some b=>cases b <;> decide

private theorem mem_tiles (c : Chart) (p : P) :
    p∈tiles c ↔ ∃t:Int,t∈[-1,0,1] ∧ centerPresent c t=true ∧ tileInFlower t p := by
  obtain ⟨w,e⟩:=c
  have ⟨a,b⟩:=covers w e
  rw [show p∈tiles ⟨w,e⟩ ↔ p∈listedTiles ⟨w,e⟩ from
    ⟨fun h=>List.contains_iff_mem.mp (List.all_eq_true.mp b p h),
     fun h=>List.contains_iff_mem.mp (List.all_eq_true.mp a p h)⟩]
  simp only [listedTiles,List.mem_flatMap,List.mem_filter,List.mem_map]
  constructor
  · rintro ⟨t,⟨ht,hc⟩,q,hq,rfl⟩
    refine ⟨t,ht,hc,?_⟩
    simpa [tileInFlower,translate] using hq
  · rintro ⟨t,ht,hc,hp⟩
    refine ⟨t,⟨ht,hc⟩,(p.1-t,p.2-t),hp,?_⟩
    simp [translate]

private theorem restore_tile (i : Nat) (k : Nat) (t : Int) (p : P)
    (eq:(k:Int)=t+i) :
    tileInFlower k (translate i p) ↔ tileInFlower t p := by
  rw [eq,translate_tile]

private theorem supported (ms : List Bool) (i : Nat) (hi:i≤ms.length) (p : P) :
    p∈tiles (chartAt ms i) ↔ ∃k:Nat,k≤ms.length ∧ (i:Int)-1≤k ∧ (k:Int)≤i+1 ∧
      tileInFlower k (translate i p) := by
  rw [mem_tiles]
  constructor
  · rintro ⟨t,ht,yes,near⟩
    rw [←center_test ms i hi t ht] at yes
    have ⟨lo,up⟩:=of_decide_eq_true yes
    have ek:(((i:Int)+t).toNat:Int)=t+i:=by rw [Int.toNat_of_nonneg lo]; omega
    refine ⟨((i:Int)+t).toNat,by omega,?_,?_,(restore_tile _ _ _ _ ek).mpr near⟩ <;>
      simp at ht <;> omega
  · rintro ⟨k,hk,lo,up,near⟩
    let t:Int:=(k:Int)-i
    have ht:t∈[(-1:Int),0,1]:=by simp [t];omega
    have eq:(k:Int)=t+i:=by dsimp [t];omega
    refine ⟨t,ht,?_,(restore_tile _ _ _ _ eq).mp near⟩
    rw [←center_test ms i hi t ht]
    simp [globalCenterPresent,t];omega

/-- Includes both unbounded end regions. Any axial tile incident at any
ordinary corner in the retained slab is present exactly when it belongs
to the union of all flowers of the original, uncut chain. The statement
also applies at any abscissa within six units of a tile center. -/
theorem full_chain_tile_at_cut (ms : List Bool) (i : Nat) (hi:i≤ms.length) (p : P) (x : Int)
    (span:center p-6≤x ∧ x≤center p+6)
    (inside:(i=0 ∨ -11<x) ∧ (i=ms.length ∨ x<7)) :
    inChain (ms.length+1) (translate i p) ↔ p∈tiles (chartAt ms i) := by
  rw [supported ms i hi]
  constructor
  · rintro ⟨k,hk,h⟩
    have range:=center_range k (translate i p) h
    rw [translate_center] at range
    exact ⟨k,by omega,by omega,by omega,h⟩
  · rintro ⟨k,hk,_,_,h⟩;exact ⟨k,by omega,h⟩

/-- Every tile meeting a side of a marked join is determined by its two
flower centers alone. This also validates the missing outward normal
used to attach the two new legs to the trisected side. -/
theorem full_chain_mark_neighborhood (ms : List Bool) (i : Nat) (hi:i≤ms.length)
    (t:Int) (ht:t= -1 ∨ t=0) (b:Bool) (q:P) (hq:q∈offsets) :
    inChain (ms.length+1) (translate i (plus (joinTile t b) q)) ↔
    plus (joinTile t b) q∈tiles (chartAt ms i) := by
  rw [supported ms i hi]
  constructor
  · rintro ⟨k,hk,h⟩
    have range:=center_range k _ h
    rw [translate_center] at range
    have s:18*t≤center (plus (joinTile t b) q) ∧ center (plus (joinTile t b) q)≤18*t+18:=by
      simp [offsets,directions] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> simp [plus,center,joinTile] <;> omega
    exact ⟨k,by omega,by omega,by omega,h⟩
  · rintro ⟨k,hk,_,_,h⟩;exact ⟨k,by omega,h⟩

/-- A split side touching this window can only carry the immediately
preceding or following mark, even at the two unbounded end slabs. -/
theorem full_chain_mark_at_cut (ms : List Bool) (i j : Nat) (hj:j<ms.length)
    (x:Int) (span:18*((j:Int)-i)+3≤x ∧ x≤18*((j:Int)-i)+15)
    (inside:(i=0 ∨ -11<x) ∧ (i=ms.length ∨ x<7)) : j+1=i ∨ j=i := by omega

/-- Global window input, with the center-presence predicate evaluated
against all n centers and joins read by their absolute chain positions. -/
def globalCutDouble (ms : List Bool) (i : Nat) :=
  let c:=chartAt ms i
  doubledFrom c (starsFrom c (croppedTiles ms i) (croppedMarks ms i))

theorem global_cut_double (ms : List Bool) (i : Nat) (hi:i≤ms.length) :
    globalCutDouble ms i=doubled (chartAt ms i) := by
  simp only [globalCutDouble,cropped_tiles ms i hi,cropped_marks,doubled,stars]

end MuThree.StripAxial
