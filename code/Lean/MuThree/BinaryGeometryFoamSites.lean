import MuThree.BinaryGeometryFoamColors

/-! Actual, disjoint red-edge neighborhoods, ordinary circle and digon
components after unzipping, and the marked short arc. The contact type is
the two-element orbit of a physical web hub under its across-edge partner.
No overcount arises from inspecting the edge from both ends. -/
namespace MuThree.BinaryGeometry.FoamSites
open BinaryRail MuThree.BinaryGeometry.Cells MuThree.BinaryGeometry.Web MuThree.BinaryGeometry.Disk
open MuThree.BinaryGeometry.Marked MuThree.BinaryGeometry.Matching MuThree.BinaryGeometry.Expansion
open MuThree.BinaryGeometry.Numbering MuThree.BinaryGeometry.PolygonPigment MuThree.BinaryGeometry.FoamColors
open MuThree.BinaryGeometry.MixedClosure MuThree.BinaryGeometry.Selected MuThree.BinaryGeometry.WebFaces
open MuThree.BinaryGeometry.Perimeters MuThree.BinaryGeometry.PrismEvaluation MuThree.Pigments

abbrev Hub (p : Layout) := Disk.Dart (binary p)

def contactRel (p : Layout) : Setoid (Hub p) where
  r d e := d=e ∨ e=(sewn (binary p)).reverse d
  iseqv := by
    refine ⟨fun _ => Or.inl rfl,?_,?_⟩
    · intro d e h
      rcases h with rfl | rfl <;> simp [(sewn _).reverse_reverse]
    · intro d e f h t
      rcases h with rfl | rfl <;> rcases t with rfl | rfl <;> simp [(sewn _).reverse_reverse]

abbrev Contact (p : Layout) := Quotient (contactRel p)

def contact (p : Layout) (d : Hub p) : Contact p := Quotient.mk _ d

theorem same_contact (p : Layout) (d e : Hub p) : contact p d=contact p e ↔ d=e ∨ e=(sewn _).reverse d :=
  ⟨fun h => @Quotient.exact _ (contactRel p) d e h,fun h => @Quotient.sound _ (contactRel p) d e h⟩

theorem two_ends (p : Layout) (d : Hub p) : d≠(sewn _).reverse d := by
  have ne := web_colors p (d,.across)
  exact fun h => ne (congrArg (hubColor p) h)

def outgoingBranch (p : Layout) (d : Hub p) (b : Bool) : CoreFlag p :=
  (d, if b then .forward else .backward)

def localContinuation (p : Layout) (d : Hub p) (b : Bool) : CoreFlag p :=
  outgoingBranch p ((sewn _).reverse d) (!b)

theorem contact_stays_colored (p : Layout) (d : Hub p) (b : Bool) :
    corePigment p (outgoingBranch p d b)=corePigment p (localContinuation p d b) := by
  cases b with | false => exact (red_unzip p d).2.1 | true => exact (red_unzip p d).1

/-- In an intermediate web the untouched contacts still have their across
edge. A completed contact connects its two pairs of opposite-colored
branches as specified above; all other neighborhoods are unchanged. -/
def doneAt (p : Layout) (done : List (Contact p)) (d : Hub p) : Prop := contact p d∈done

theorem unzip_one (p : Layout) (done : List (Contact p)) (d : Hub p) (fresh : ¬doneAt p done d) :
    (∀ e : Hub p, doneAt p (contact p d::done) e ↔
      doneAt p done e ∨ e=d ∨ e=(sewn _).reverse d) ∧
    ¬doneAt p done ((sewn _).reverse d) ∧
    ∀ b, corePigment p (outgoingBranch p d b)=corePigment p (localContinuation p d b) := by
  have ends : contact p ((sewn _).reverse d)=contact p d := ((same_contact p _ _).mpr (Or.inr rfl)).symm
  refine ⟨?_,by simpa [doneAt,ends] using fresh,contact_stays_colored p d⟩
  intro e
  rw [doneAt,List.mem_cons,eq_comm (a:=contact p e),same_contact]
  unfold doneAt
  grind

/-- After all contacts are smoothed, every strand circuit is the unique
one at its exposed corner. Its only possible rim patch is at this corner,
so there are two gray ends exactly when marked and zero otherwise. -/
theorem one_rim_patch (p : Layout) (d : Hub p) :
    ∃ x : Exposed (binary p), Orbit (smoothNext p) d (.rim x) ∧
      ∀ y : Exposed (binary p), Orbit (smoothNext p) d (.rim y) ↔ y=x := by
  exact ⟨corner p d,(smooth_components p d _).mpr rfl,fun y => (smooth_components p d y).trans eq_comm⟩

def grayEnds (p : Layout) (d : Hub p) (l : Leg p) := Orbit (smoothNext p) d (.rim l.1.val)

theorem gray_at_marked (p : Layout) (x : MarkedCorner p) (l : Leg p) :
    grayEnds p (.rim x.val) l ↔ l=(x,.left) ∨ l=(x,.right) := by
  rw [grayEnds,smooth_components]
  change cornerKey (binary p) ((sewn (binary p)).tail (.inside x.val))=l.1.val ↔ _
  rw [cornerKey_at]
  obtain ⟨y,k⟩ := l
  cases k <;> simp [Subtype.ext_iff,eq_comm]

theorem gray_at_unmarked (p : Layout) (x : Exposed (binary p)) (no : marks p x=false) :
    ∀ l : Leg p, ¬ grayEnds p (.rim x) l := by
  intro l h
  have eq := (smooth_components p (.rim x) l.1.val).mp h
  change cornerKey (binary p) ((sewn (binary p)).tail (.inside x.val))=l.1.val at eq
  rw [cornerKey_at] at eq
  have yes := l.1.property
  simp_all

/-- The middle material edge of a marked patch meets its two subdivision
vertices without visiting a red contact. Cutting this short edge instead
produces the gray matching strand and its long-color circle. -/
theorem gray_unzip (p : Layout) (x : MarkedCorner p) :
    originalArc .left .middle=(.x,.y) ∧ originalArc .right .middle=(.y,.x) ∧
    pigment p (.inserted (x,.left) .pendant)=.zeta ∧
    pigment p (.inserted (x,.right) .pendant)=.zeta ∧
    pigment p (.inserted (x,.left) .exterior)=primary (longBit p x.val) ∧
    pigment p (.inserted (x,.right) .exterior)=primary (longBit p x.val) ∧
    pigment p (.inserted (x,.left) .middle)≠primary (longBit p x.val) ∧
    primary (longBit p x.val)≠.zeta := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩ <;> cases eq : longBit p x.val <;> simp [pigment,primary,eq]

/-- Finite inventories support arbitrary local comparisons without any
choice of a Tait coloring or an association of transfer paths to foams. -/
structure Roster (A : Type) where
  items : List A
  distinct : items.Nodup
  full (a : A) : a∈items

private noncomputable def distinctList (xs : List A) : List A := by
  classical
  exact xs.foldr (fun a l => if a∈l then l else a::l) []

private theorem distinctList_spec (xs : List A) : (distinctList xs).Nodup ∧ ∀ a, a∈distinctList xs ↔ a∈xs := by
  classical
  induction xs with
  | nil => simp [distinctList]
  | cons x xs ih =>
    change (if x∈distinctList xs then distinctList xs else x::distinctList xs).Nodup ∧ _
    by_cases h : x∈distinctList xs
    · refine ⟨by simpa [h] using ih.1,?_⟩
      intro a; change a∈(if x∈distinctList xs then distinctList xs else x::distinctList xs) ↔ _
      have hx := (ih.2 x).mp h
      simp [h,ih.2]; grind
    · refine ⟨by simp [h,ih.1],?_⟩
      intro a; change a∈(if x∈distinctList xs then distinctList xs else x::distinctList xs) ↔ _
      simp [h,ih.2]

noncomputable def cover (as : List A) (full : ∀ a, a∈as) : Roster A :=
  ⟨distinctList as,(distinctList_spec as).1,fun a => ((distinctList_spec as).2 a).mpr (full a)⟩

noncomputable def Roster.map (r : Roster A) (f : A → B) (onto : ∀ b, ∃ a, f a=b) : Roster B :=
  cover (r.items.map f) (fun b => by obtain ⟨a,h⟩ := onto b; exact List.mem_map.mpr ⟨a,r.full _,h⟩)

noncomputable def Roster.subset (r : Roster A) (P : A → Prop) : Roster {a // P a} := by
  classical
  let xs := r.items.filter P
  let mk (x : {a // a∈xs}) : {a // P a} := ⟨x.val,(List.mem_filter.mp x.property).2 |> of_decide_eq_true⟩
  apply cover (xs.attach.map mk)
  intro a
  let x : {a // a∈xs} := ⟨a.val,List.mem_filter.mpr ⟨r.full _,by simp [a.property]⟩⟩
  exact List.mem_map.mpr ⟨x,List.mem_attach _ _,Subtype.ext rfl⟩

noncomputable def sideRoster (w : List Move) : Roster (Side (ofWord w)) := by
  let p := ofWord w
  let pairs := (faces w).flatMap (fun f => (List.range (p.size f)).map (fun i => (f,i)))
  have good (s : Face × Nat) : s∈pairs ↔ p.validFace s.1 ∧ s.2<p.size s.1 := by
    obtain ⟨f,i⟩ := s
    simp [pairs,List.mem_flatMap,faces_exact,p]
  let create (x : {s // s∈pairs}) : Side p := ⟨x.val,(good x.val).mp x.property⟩
  apply cover (pairs.attach.map create)
  intro i
  let x : {s // s∈pairs} := ⟨i.val,(good i.val).mpr i.property⟩
  exact List.mem_map.mpr ⟨x,List.mem_attach _ _,Subtype.ext rfl⟩

noncomputable def cornerRoster (w : List Move) : Roster (Exposed (binary (ofWord w))) := (sideRoster w).subset _
noncomputable def markedRoster (w : List Move) : Roster (MarkedCorner (ofWord w)) := (cornerRoster w).subset _

noncomputable def contactRoster (w : List Move) : Roster (Contact (ofWord w)) := by
  let p := ofWord w
  let d := (sideRoster w).items.map (Disk.Dart.inside (c:=binary p)) ++ (cornerRoster w).items.map Disk.Dart.rim
  have full (s : Hub p) : s∈d := by
    cases s with
    | inside i => exact List.mem_append_left _ (List.mem_map.mpr ⟨i,(sideRoster w).full _,rfl⟩)
    | rim x => exact List.mem_append_right _ (List.mem_map.mpr ⟨x,(cornerRoster w).full _,rfl⟩)
  exact (cover d full).map (contact p) (fun c => Quotient.inductionOn c (fun a => ⟨a,rfl⟩))

end MuThree.BinaryGeometry.FoamSites
