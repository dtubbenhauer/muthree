import MuThree.BinaryGeometryPortSchedule

/-! Each polygon edge owns two trivalent hubs per sheet. This roster
assigns each to precisely one of the pieces of the word, even if several
ears meet the very same lower rail. -/
namespace MuThree.BinaryGeometry.PartRoster
open BinaryRail MuThree.BinaryGeometry.Cells MuThree.BinaryGeometry.Schedule MuThree.BinaryGeometry.Traversal
open MuThree.BinaryGeometry.Incidence MuThree.BinaryGeometry.Numbering MuThree.BinaryGeometry.Pieces
open MuThree.BinaryGeometry.FragmentGraphs MuThree.BinaryGeometry.FragmentStars

def lastPiece (p : Layout) (g : Nat) : Piece := if g+1=p.gaps then .right else .move (.D g)

def location (p : Layout) : Name → Piece × Nat
  | .chord (.rung 0) => (.left,4)
  | .chord (.rung (j+1)) => (lastPiece p j,6)
  | .chord (.ear j k) => (.move (.A j k),4)
  | .free (.ear j k i) => (.move (.A j k),5+i)
  | .free (.cap false i) => (.left,5+i)
  | .free (.cap true i) => (.right,7+i)
  | .free (.top j a) => (if a<p.height j then .move (.A j a) else lastPiece p j,0)
  | .free (.topEnd j) => (lastPiece p j,4)
  | .free (.bottom j b) => (lastPiece p j,if b then 5 else 1)

abbrev Valid := Fitting.nameValid

theorem unique_address (p : Layout) (q : Piece) (adm : admissible p q) (i : Nat) (hi : i∈owns (kind q)) :
    location p (rename p q i)=(q,i) := by
  have pos := p.nonempty
  cases q with
  | left =>
    simp [owns,internal,kind] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  | right =>
    have eqn : p.gaps-1+1=p.gaps := by omega
    simp [owns,internal,kind] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals try rfl
    all_goals cases h : p.gaps with
      | zero => omega
      | succ g => simp [rename,location,lastPiece,h]
  | move s =>
    cases s with
    | A j k =>
      change j<p.gaps ∧ k<p.height j at adm
      simp [owns,internal,kind] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals simp [rename,location,adm.2]
    | D j =>
      change j+1<p.gaps at adm
      simp [owns,internal,kind] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl <;> simp [rename,location,lastPiece,Nat.ne_of_lt adm]

theorem all_addresses (p : Layout) (e : Name) (good : Valid p e) :
    admissible p (location p e).1 ∧ (location p e).2∈owns (kind (location p e).1) ∧
    rename p (location p e).1 (location p e).2=e := by
  have pos := p.nonempty
  cases e with
  | chord j =>
    cases j with
    | rung j =>
      change j≤p.gaps at good
      cases j with
      | zero => simp [location,admissible,kind,owns,internal,rename]
      | succ j =>
        by_cases last : j+1=p.gaps
        · simp [location,lastPiece,last,admissible,kind,owns,internal,rename]
        · simp [location,lastPiece,last,admissible,validTag,kind,owns,internal,rename]
          omega
    | ear j a =>
      change j<p.gaps ∧ a<p.height j at good
      simp [location,admissible,validTag,kind,owns,internal,rename,good]
  | free f =>
    cases f with
    | cap r i =>
      change i<5 at good
      have bound : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
      cases r <;> rcases bound with rfl|rfl|rfl|rfl|rfl <;> simp [location,admissible,kind,owns,internal,rename]
    | ear j a i =>
      change j<p.gaps ∧ a<p.height j ∧ i<5 at good
      have bound : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
      rcases bound with rfl|rfl|rfl|rfl|rfl <;> simp [location,admissible,validTag,kind,owns,internal,rename,good.1,good.2.1]
    | top j a =>
      change j<p.gaps ∧ a≤p.height j at good
      by_cases early : a<p.height j
      · simp [location,early,admissible,validTag,kind,owns,internal,rename,good.1]
      · have endRow : a=p.height j := by omega
        subst a
        by_cases last : j+1=p.gaps
        · have eqn : p.gaps-1=j := by omega
          simp [location,lastPiece,last,admissible,kind,owns,internal,rename,eqn]
        · simp [location,lastPiece,last,admissible,kind,owns,internal,rename,validTag]
          omega
    | topEnd j =>
      change j<p.gaps at good
      by_cases last : j+1=p.gaps
      · have eqn : p.gaps-1=j := by omega
        simp [location,lastPiece,last,admissible,kind,owns,internal,rename,eqn]
      · simp [location,lastPiece,last,admissible,kind,owns,internal,rename,validTag]
        omega
    | bottom j b =>
      change j<p.gaps at good
      by_cases last : j+1=p.gaps
      · have eqn : p.gaps-1=j := by omega
        cases b <;> simp [location,lastPiece,last,admissible,kind,owns,internal,rename,eqn]
      · cases b <;> simp [location,lastPiece,last,admissible,kind,owns,internal,rename,validTag] <;> omega

def cornerHome (p : Layout) : FreeKey → Piece
  | .cap false _ | .top 0 0 => .left
  | .cap true _ => .right
  | .ear j a _ | .top j (a+1) => .move (.A j a)
  | .top (j+1) 0 => .move (.D j)
  | .topEnd j | .bottom j _ => lastPiece p j

theorem corner_owner (p : Layout) (q : Piece) (hq : admissible p q) (k : FreeKey) (h : k∈vertices p q) :
    cornerHome p k=q := by
  have pos := p.nonempty
  cases q with
  | left => simp [vertices,leftKeys] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  | right =>
    simp [vertices,lastKeys,rightKeys] at h
    have last : p.gaps-1+1=p.gaps := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [cornerHome,lastPiece,last]
  | move t =>
    cases t with
    | A j a => simp [vertices,innerKeys] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> cases j <;> rfl
    | D j =>
      change j+1<p.gaps at hq
      simp [vertices,innerKeys] at h
      rcases h with rfl|rfl|rfl|rfl <;> simp [cornerHome,lastPiece,Nat.ne_of_lt hq]

theorem every_corner (p : Layout) (k : NamedFree p) :
    admissible p (cornerHome p k.val) ∧ k.val∈vertices p (cornerHome p k.val) := by
  let good (z : FreeKey) := ∃ q, admissible p q ∧ z∈vertices p q
  have existsPiece : ∀ z, validFree p z → good z := (cover p good).mpr
    ⟨fun z hz=>⟨.left,trivial,hz⟩,fun z hz=>⟨.right,trivial,List.mem_append_right _ hz⟩,
     fun z hz=>⟨.right,trivial,List.mem_append_left _ hz⟩,fun t ht z hz=>⟨.move t,ht,hz⟩⟩
  obtain ⟨q,hq,h⟩ := existsPiece k.val k.property
  rw [corner_owner p q hq _ h]
  exact ⟨hq,h⟩

/-- A signed edge has exactly one actual hub (on its appropriate bank).
On an unglued side the other bank is the exterior rim. On a shared side
it is the other polygon. -/
def liftHub (p : Layout) : Edge p → Bool → FoamSites.Hub p
  | .inl k,b => if b=reversedFree k.val then .inside (freeSide p k) else .rim (MarkedCensus.exposedKey p k)
  | .inr j,b => .inside (joinSide p j b)

theorem stored_lift (p : Layout) (e : Edge p) (b : Bool) :
    Sectors.stored p (liftHub p e b)=(forget e,b) := by
  cases e with
  | inr j => exact chord_address p j.val b j.property
  | inl k =>
    have eqn := free_address p k.val k.property
    by_cases eq : b=reversedFree k.val
    · subst b; simpa only [liftHub,if_true,eq_self] using eqn
    · simp only [liftHub,if_neg eq]
      change invert (rawAddress p (freeLocation p k.val))=_
      rw [eqn]
      cases b <;> cases h : reversedFree k.val <;> simp_all [invert,forget]

theorem hub_roster (p : Layout) (d : FoamSites.Hub p) : ∃ e b, liftHub p e b=d := by
  cases d with
  | rim x =>
    let k := PhysicalMinimal.nameOf p x
    refine ⟨.inl k,!reversedFree k.val,?_⟩
    simp [liftHub,PhysicalMinimal.named_inverse,k]
  | inside s =>
    cases h : owner p s.val.1 s.val.2 with
    | none =>
      have free : (binary p).glued s=false := by change (owner p s.val.1 s.val.2).isSome=false; rw [h]; rfl
      let x : Disk.Exposed (binary p) := ⟨s,free⟩
      let k := PhysicalMinimal.nameOf p x
      have eqn := congrArg Subtype.val (PhysicalMinimal.named_inverse p x)
      exact ⟨.inl k,reversedFree k.val,by simp only [liftHub,if_true,eq_self]; exact congrArg _ eqn⟩
    | some pair =>
      obtain ⟨j,b⟩ := pair
      let k : NamedJoin p := ⟨j,(owner_spec p s j b h).1⟩
      refine ⟨.inr k,b,?_⟩
      change Disk.Dart.inside (joinSide p k b)=.inside s
      exact congrArg _ (Subtype.ext (owner_spec p s j b h).2)

private theorem forget_inj {p : Layout} (a b : Edge p) (h : forget a=forget b) : a=b := by
  cases a <;> cases b <;> simp_all [forget,Subtype.ext_iff]

theorem stored_injective (p : Layout) (x y : FoamSites.Hub p) (h : Sectors.stored p x=Sectors.stored p y) : x=y := by
  obtain ⟨a,i,rfl⟩ := hub_roster p x
  obtain ⟨b,j,rfl⟩ := hub_roster p y
  rw [stored_lift,stored_lift] at h
  rw [forget_inj a b (congrArg Prod.fst h),show i=j from congrArg Prod.snd h]

end MuThree.BinaryGeometry.PartRoster
