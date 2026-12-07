import MuThree.BinaryGeometryMixedClosure

/-! Exact census of marked sites in the side-paired dissection. The two caps
and the final subdivision account for twelve initial arcs. An ear contributes
five and a rung contributes three, all at distinct corners. -/
namespace MuThree.BinaryGeometry.MarkedCensus
open BinaryRail MuThree.BinaryGeometry.Cells MuThree.BinaryGeometry.Numbering MuThree.BinaryGeometry.Incidence
open MuThree.BinaryGeometry.Marked MuThree.BinaryGeometry.Matching MuThree.BinaryGeometry.Disk
open MuThree.BinaryGeometry.Schedule MuThree.BinaryGeometry.Traversal

def keyMark : FreeKey → Bool
  | .top _ _ | .cap true 0 => false
  | _ => true

def exposedKey (p : Layout) (k : NamedFree p) : Exposed (binary p) := ⟨freeSide p k,free_unglued p k⟩

theorem marks_key (p : Layout) (k : NamedFree p) : marks p (exposedKey p k)=keyMark k.val := by
  obtain ⟨k,hk⟩ := k
  let s := prevAt p (freeLocation p k)
  change (match owner p s.1 s.2 with | none => true | some (.rung _,r) => !r | some (.ear _ _,r) => r)=_
  cases k with
  | cap b k =>
    change k<5 at hk
    have list : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
    cases b <;> rcases list with rfl|rfl|rfl|rfl|rfl <;> rfl
  | ear j t k => cases k <;> rfl
  | top j k =>
    obtain ⟨hj,hk⟩ := hk
    cases k with
    | zero => rfl
    | succ k =>
      simp [s,prevAt,freeLocation,retreat,owner,keyMark,show 2*(k+1)≠2*p.height j+3 by omega,
        show 2*(k+1)≤2*p.height j by omega,show 2*(k+1)≠0 by omega]
  | topEnd j => simp [s,prevAt,freeLocation,retreat,owner,keyMark]
  | bottom j b => cases b <;> simp [s,prevAt,freeLocation,retreat,owner,keyMark,show ¬(2*p.height j+4≤2*p.height j) by omega]

def fixed (p : Layout) : List FreeKey :=
  [.cap false 0,.cap false 1,.cap false 2,.cap false 3,.cap false 4,
   .cap true 1,.cap true 2,.cap true 3,.cap true 4,
   .topEnd (p.gaps-1),.bottom (p.gaps-1) false,.bottom (p.gaps-1) true]

def extras : Tag → List FreeKey
  | .A j t => [.ear j t 0,.ear j t 1,.ear j t 2,.ear j t 3,.ear j t 4]
  | .D j => [.topEnd j,.bottom j false,.bottom j true]

def keys (w : List Move) := fixed (ofWord w) ++ (phases w).flatMap extras

private theorem fixed_iff (p : Layout) (k : FreeKey) : k∈fixed p ↔
    match k with
    | .cap false i => i<5 | .cap true i => 0<i ∧ i<5
    | .topEnd j | .bottom j _ => j=p.gaps-1 | _ => False := by
  cases k with
  | cap b i => cases b <;> simp [fixed] <;> omega
  | ear _ _ _ | top _ _ | topEnd _ => simp [fixed]
  | bottom j b => cases b <;> simp [fixed]

private theorem extras_iff (t : Tag) (k : FreeKey) : k∈extras t ↔
    match t,k with
    | .A j a,.ear i e r => i=j ∧ e=a ∧ r<5
    | .D j,.bottom i _ | .D j,.topEnd i => i=j
    | _,_ => False := by
  cases t <;> cases k <;> simp [extras] <;> first | omega | grind

theorem marked_iff (w : List Move) (k : FreeKey) : k∈keys w ↔ validFree (ofWord w) k ∧ keyMark k=true := by
  let p := ofWord w
  have pos := p.nonempty
  simp only [keys,List.mem_append,List.mem_flatMap,fixed_iff]
  change (_ ∨ ∃ t∈phases w, k∈extras t) ↔ validFree p k ∧ keyMark k=true
  constructor
  · rintro (hf|⟨t,hw,ht⟩)
    · cases k with
      | cap b i => cases b <;> cases i <;> simp_all [validFree,keyMark]
      | topEnd j | bottom j r => simp_all [validFree,keyMark,p]; omega
      | ear _ _ _ | top _ _ => contradiction
    · have v := (phase_iff w t).mp hw
      have e := (extras_iff t k).mp ht
      cases t <;> cases k <;> simp [validTag,validFree,keyMark] at * <;> grind
  · rintro ⟨v,m⟩
    cases k with
    | cap b i => left; cases b <;> cases i <;> simp_all [validFree,keyMark]
    | top _ _ => contradiction
    | ear j a i =>
      right
      exact ⟨.A j a,(phase_iff w _).mpr ⟨v.1,v.2.1⟩,(extras_iff _ _).mpr ⟨rfl,rfl,v.2.2⟩⟩
    | topEnd j | bottom j r =>
      change j<p.gaps at v
      by_cases eq : j=p.gaps-1
      · exact Or.inl eq
      · exact Or.inr ⟨.D j,(phase_iff w _).mpr (by change j+1<p.gaps;omega),(extras_iff _ _).mpr rfl⟩

theorem keys_nodup (w : List Move) : (keys w).Nodup := by
  apply List.nodup_append.mpr
  have pos := (ofWord w).nonempty
  refine ⟨?_,?_,?_⟩
  · simp [fixed]
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro t _; cases t <;> simp [extras]
    · apply (tags_nodup 0 (heights w)).imp
      intro t u diff k hk l hl eq
      subst l
      have h := (extras_iff t k).mp hk
      have g := (extras_iff u k).mp hl
      cases t <;> cases u <;> cases k <;> simp_all
  · intro k hk l hl eq
    subst l
    have f := (fixed_iff _ _).mp hk
    obtain ⟨t,hw,ht⟩ := List.mem_flatMap.mp hl
    have left := (extras_iff _ _).mp ht
    have v := (phase_iff w _).mp hw
    cases t <;> cases k <;> simp_all [validTag] <;> omega

theorem keys_length (w : List Move) : (keys w).length=12+5*w.count .A+3*w.count .D := by
  have weights (ts : List Tag) : (ts.flatMap extras).length=5*(ts.map Tag.move).count .A+3*(ts.map Tag.move).count .D := by
    induction ts with
    | nil => rfl
    | cons t ts ih => cases t <;> simp [extras,Tag.move,ih] <;> omega
  simp [keys,weights,phase_moves,fixed]; omega

private theorem exposed_inj (p : Layout) {k l : NamedFree p} (h : exposedKey p k=exposedKey p l) : k=l := by
  have side : freeSide p k=freeSide p l := congrArg Subtype.val h
  have e := congrArg (fun s => (address p s).1) side
  simpa only [address_free,Sum.inl.injEq] using e

/-- Actual digons in the mixed closure are indexed by these marked
corners. The list is duplicate-free, and the partner of each of their
legs is the other leg at exactly that corner. -/
theorem marked_corner_census (w : List Move) :
    let p := ofWord w
    ∃ xs : List (MarkedCorner p), xs.Nodup ∧ xs.length=12+5*w.count .A+3*w.count .D ∧
      ∀ x : MarkedCorner p, x∈xs := by
  let p := ofWord w
  let id (k : {k // k∈keys w}) : NamedFree p := ⟨k.val,((marked_iff w k.val).mp k.property).1⟩
  let build (k : {k // k∈keys w}) : MarkedCorner p :=
    ⟨exposedKey p (id k),(marks_key p (id k)).trans ((marked_iff w k.val).mp k.property).2⟩
  refine ⟨(keys w).attach.map build,?_,by simpa using keys_length w,?_⟩
  · have nd : (keys w).attach.Pairwise (fun a b => a.val≠b.val) := List.pairwise_map.mp (by
      simpa only [List.attach_map_subtype_val] using keys_nodup w : ((keys w).attach.map Subtype.val).Nodup)
    apply List.pairwise_map.mpr
    exact nd.imp fun h e => h (congrArg (fun z : NamedFree p => z.val) (exposed_inj p (congrArg Subtype.val e)))
  · intro x
    obtain ⟨k,hk⟩ := free_complete p x.val
    have he : exposedKey p k=x.val := Subtype.ext (Subtype.ext hk)
    have hm := x.property
    rw [←he,marks_key] at hm
    let y : {k // k∈keys w} := ⟨k.val,(marked_iff w k.val).mpr ⟨k.property,hm⟩⟩
    exact List.mem_map.mpr ⟨y,List.mem_attach _ _,Subtype.ext he⟩

end MuThree.BinaryGeometry.MarkedCensus
