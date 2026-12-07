import MuThree.BinaryGeometryFoamSites

/-! ## The colored reduction movie for the side-paired binary web

The operations are indexed by the actual red contacts, marked digons, and
smoothed corner circles. Each occurs once, every unzip precedes the caps,
and each local color is read from its actual support. A comparison with a
colored foam category requires only the single local reflected zip/circle
laws in arbitrary surrounding diagrams. -/
namespace MuThree.BinaryGeometry.FoamMovie
open BinaryRail MuThree.BinaryGeometry.Cells MuThree.BinaryGeometry.Web MuThree.BinaryGeometry.Disk
open MuThree.BinaryGeometry.Marked MuThree.BinaryGeometry.Matching MuThree.BinaryGeometry.WebFaces
open MuThree.BinaryGeometry.FoamColors MuThree.BinaryGeometry.FoamSites MuThree.Pigments MuThree.FoamTrace

noncomputable def witness (p : Layout) (c : Contact p) : Hub p :=
  Classical.choose (Quotient.inductionOn c (fun a => ⟨a,rfl⟩) : ∃ d, contact p d=c)

theorem witness_site (p : Layout) (c : Contact p) : contact p (witness p c)=c :=
  Classical.choose_spec (Quotient.inductionOn c (fun a => ⟨a,rfl⟩) : ∃ d, contact p d=c)

inductive Event (p : Layout) where
  | red (site : Contact p)
  | digon (site : MarkedCorner p)
  | cap (site : Exposed (binary p))

noncomputable def localStep (p : Layout) : Event p → Local
  | .red c => let d := witness p c
              .zip (corePigment p (d,.forward)) (corePigment p (d,.backward)) (red_unzip p d).2.2.1
  | .digon x => .zip (primary (longBit p x.val)) .zeta (by cases longBit p x.val <;> decide)
  | .cap x => .circle (primary (longBit p x))

noncomputable def itinerary (w : List Move) : List (Event (ofWord w)) :=
  (contactRoster w).items.map Event.red ++ (markedRoster w).items.map Event.digon ++ (cornerRoster w).items.map Event.cap

theorem sequenced_once (w : List Move) : (itinerary w).Nodup ∧ ∀ e, e∈itinerary w := by
  constructor
  · apply List.nodup_append.mpr
    refine ⟨?_,List.pairwise_map.mpr ((cornerRoster w).distinct.imp (fun h e => h (Event.cap.inj e))),?_⟩
    · apply List.nodup_append.mpr
      refine ⟨List.pairwise_map.mpr ((contactRoster w).distinct.imp (fun h e => h (Event.red.inj e))),
        List.pairwise_map.mpr ((markedRoster w).distinct.imp (fun h e => h (Event.digon.inj e))),?_⟩
      rintro _ ha _ hb e
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      cases e
    · rintro _ ha _ hb e
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      rcases List.mem_append.mp ha with h|h <;> obtain ⟨_,_,rfl⟩ := List.mem_map.mp h <;> cases e
  · intro e
    cases e with
    | red c => simp [itinerary,(contactRoster w).full c]
    | digon x => simp [itinerary,(markedRoster w).full x]
    | cap x => simp [itinerary,(cornerRoster w).full x]

def Event.phase : Event p → Nat | .red _ => 0 | .digon _ => 1 | .cap _ => 2

theorem chronological (w : List Move) : (itinerary w).Pairwise (fun a b => a.phase≤b.phase) := by
  apply List.pairwise_append.mpr
  have same {A} (xs : List A) (f : A→Event (ofWord w)) (n : Nat) (h : ∀ x, (f x).phase=n) :
      (xs.map f).Pairwise (fun a b => a.phase≤b.phase) := by
    apply List.pairwise_map.mpr
    exact List.pairwise_of_forall (fun _ _ => by simp only [h]; exact Nat.le_refl _)
  refine ⟨?_,same _ _ 2 (fun _ => rfl),?_⟩
  · apply List.pairwise_append.mpr
    refine ⟨same _ _ 0 (fun _ => rfl),same _ _ 1 (fun _ => rfl),?_⟩
    intro a ha b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb; simp [Event.phase]
  · intro a ha b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    rcases List.mem_append.mp ha with h|h <;> obtain ⟨_,_,rfl⟩ := List.mem_map.mp h <;> simp [Event.phase]

/-- A category interpretation of single local reflected operations. This
interface quantifies over arbitrary site and context types. A context need
only supply a valid next diagram for its listed operation. -/
structure LocalLaws (C : ColoredCategory) (S G : Type) (label : S→Local)
    (valid : G→S→Prop) (next : G→S→G) where
  object : G → C.Obj
  down (g : G) (s : S) : valid g s → C.Hom (object g) (object (next g s))
  up (g : G) (s : S) : valid g s → C.Hom (object (next g s)) (object g)
  negative (g : G) (s : S) : valid g s → Bool
  reflected (g : G) (s : S) (h : valid g s) : C.comp (down g s h) (up g s h) =
    C.act (signedValue (negative g s h) (weight (label s))) (C.ident (object (next g s)))

inductive Path (ok : G→S→Prop) (next : G→S→G) : G→List S→G→Prop where
  | nil g : Path ok next g [] g
  | cons {g h} (s : S) {ss} : ok g s → Path ok next (next g s) ss h → Path ok next g (s::ss) h

theorem empty_path {ok : G→S→Prop} {next} {g h : G} (p : Path ok next g [] h) : g=h := by
  cases p; rfl

theorem split_path {ok : G→S→Prop} {next} {g h : G} {s : S} {ss} (p : Path ok next g (s::ss) h) :
    ok g s ∧ Path ok next (next g s) ss h := by cases p with | cons _ v ts => exact ⟨v,ts⟩

noncomputable def extend {C : ColoredCategory} {S G} {lab : S→Local} {ok : G→S→Prop} {next}
    (laws : LocalLaws C S G lab ok next) {x : C.Obj} {g h : G} (ss : List S) (path : Path ok next g ss h)
    (start : Reduction C x (laws.object g)) : Reduction C x (laws.object h) :=
  match ss with
  | [] => empty_path path ▸ start
  | s::rest => let v := (split_path path).1
               extend laws rest (split_path path).2
                 (.append start (lab s) (laws.negative _ _ v) (laws.down _ _ v) (laws.up _ _ v) (laws.reflected _ _ v))

private theorem steps_extend {C : ColoredCategory} {S G} {lab : S→Local} {ok : G→S→Prop} {next}
    (laws : LocalLaws C S G lab ok next) {x : C.Obj} {g h : G} (ss : List S) (path : Path ok next g ss h)
    (start : Reduction C x (laws.object g)) : steps (extend laws ss path start)=(ss.map lab).reverse++steps start := by
  induction ss generalizing g x with
  | nil => have eq := empty_path path; cases eq; rfl
  | cons s ss ih => rw [extend,ih]; simp [steps,List.append_assoc]

def admissible (p : Layout) (done : List (Event p)) (s : Event p) :=
  s∉done ∧ ∀ t : Event p, t.phase<s.phase → t∈done

def addEvent (done : List (Event p)) (s : Event p) := s::done

theorem walk_all {A : Type} (phase : A→Nat) (xs past : List A) (distinct : (past.reverse++xs).Nodup)
    (complete : ∀ a, a∈past ∨ a∈xs) (sort : xs.Pairwise (fun a b => phase a≤phase b)) :
    Path (fun done s => s∉done ∧ ∀ t, phase t<phase s → t∈done) (fun d s => s::d)
      past xs (xs.reverse++past) := by
  induction xs generalizing past with
  | nil => simp; exact .nil _
  | cons s ss ih =>
    have old := List.nodup_append.mp distinct
    have ds := List.nodup_cons.mp old.2.1
    have fresh : s∉past := by
      intro h; exact old.2.2 s (by simpa using h) s (by simp) rfl
    have ok (t : A) (early : phase t<phase s) : t∈past := by
      rcases complete t with h|h; exact h
      rcases List.mem_cons.mp h with rfl|hm
      · omega
      · have := (List.pairwise_cons.mp sort).1 t hm; omega
    have nd : ((s::past).reverse++ss).Nodup := by simpa [List.append_assoc] using distinct
    have all (a : A) : a∈s::past ∨ a∈ss := by have h := complete a; simp_all; grind
    have r := ih (s::past) nd all (List.pairwise_cons.mp sort).2
    simpa [List.append_assoc] using Path.cons s ⟨fresh,ok⟩ r

theorem physical_path (w : List Move) : Path (admissible (ofWord w)) addEvent [] (itinerary w) (itinerary w).reverse := by
  obtain ⟨nd,all⟩ := sequenced_once w
  simpa [admissible,addEvent] using walk_all Event.phase (itinerary w) [] (by simpa using nd) (by simpa using all) (chronological w)

noncomputable def reduction (w : List Move) (C : ColoredCategory)
    (laws : LocalLaws C _ _ (localStep (ofWord w)) (admissible (ofWord w)) addEvent) :
    Reduction C (laws.object []) (laws.object (itinerary w).reverse) :=
  extend laws _ (physical_path w) (.stop _)

theorem steps_of_reduction (w : List Move) (C : ColoredCategory)
    (laws : LocalLaws C _ _ (localStep (ofWord w)) (admissible (ofWord w)) addEvent) :
    steps (reduction w C laws)=((itinerary w).map (localStep (ofWord w))).reverse := by
  simp [reduction,steps_extend,steps]

/-- Doubling the matching traces the two ends of each marked arc. Each
component is a single matching cycle, and its pigment is ζ. -/
theorem matching_circles (p : Layout) (l k : Leg p) : Orbit matching l k ↔ l.1=k.1 := by
  constructor
  · intro e; induction e with
    | refl | edge => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih jh => exact ih.trans jh
  · intro h
    obtain ⟨x,i⟩ := l; obtain ⟨y,j⟩ := k
    change x=y at h; subst y
    cases i <;> cases j <;> first | exact .refl _ | exact .edge _

noncomputable def grayTrace (w : List Move) := evaluation (List.replicate (markedRoster w).items.length (.circle .zeta))

theorem gray_unit (w : List Move) : unit (grayTrace w) := unit_evaluation _

/-- The original unit/divisibility argument for the physical site movie.
The category comparison is local at each colored zip or cap. Closure of
the matching is the product of one ζ-circle for each marked corner. -/
theorem physical_inclusion_primitive (w : List Move) (C : ColoredCategory)
    (laws : LocalLaws C _ _ (localStep (ofWord w)) (admissible (ofWord w)) addEvent)
    (trace : C.Hom (laws.object (itinerary w).reverse) (laws.object (itinerary w).reverse) → E)
    (linear : ∀ a f, trace (C.act a f)=times a (trace f))
    (negative : Bool)
    (circleLaw : trace (C.ident (laws.object (itinerary w).reverse))=signedValue negative (grayTrace w))
    (index : Int) (divides : ∃ v, trace (C.comp (projection (reduction w C laws)) (inclusion (reduction w C laws)))=scale index v) :
    index.natAbs=1 :=
  inclusion_primitive (reduction w C laws) trace linear (circleLaw ▸ unit_signedValue negative (gray_unit w)) index divides

end MuThree.BinaryGeometry.FoamMovie
