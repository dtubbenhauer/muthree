import MuThree.BinaryGeometryPlanar
import MuThree.SmallPairings

/-! ## Theorem 1B.1 for the physical web and its full integral pairing

The word chooses a side-paired ribbon web, its selected faces, and its
matching. The small cases use the literal flower and theta rotations. The
inputs below interpret the elementary spider and foam operations; no input
contains the count, the prism recurrence, the rank-one conclusion, either
unit index, or the full scalar ideal of the chosen family. -/
set_option maxHeartbeats 600000
namespace MuThree.BinaryGeometry.IntegerPairings
open BinaryRail MuThree.BinaryGeometry.Cells MuThree.BinaryGeometry.Numbering MuThree.BinaryGeometry.Fitting
open MuThree.BinaryGeometry.FoamColors MuThree.BinaryGeometry.FoamSites MuThree.BinaryGeometry.FoamMovie
open MuThree.BinaryGeometry.MarkedCensus MuThree.BinaryGeometry.PhysicalMinimal MuThree.BinaryGeometry.DigonLaw
open MuThree.BinaryGeometry.Connected MuThree.BinaryGeometry.Size MuThree.BinaryGeometry.Pairing
open MuThree.BinaryGeometry.IntegralStages MuThree.BinaryGeometry.Census MuThree.BinaryGeometry.Robert
open MuThree.BinaryGeometry.Marked MuThree.BinaryGeometry.Web MuThree.BinaryGeometry.WebFaces
open MuThree.BinaryGeometry.Expansion MuThree.BinaryGeometry.Matching MuThree.BinaryGeometry.Selected
open MuThree.MixedHom MuThree.Pigments MuThree.FoamTrace MuThree.PrismRungs MuThree.Prisms

/-- Khovanov's graded dimension and integral freeness evaluated on a mixed
closure, including the boundary grading shift. -/
structure GradedRank (P : Presentation) (br : WebMu.Laurent) (legs : Nat) where
  basis : Basis P ((WebMu.Laurent.coeff br (legs:Int)).toNat)

/-- An integral composition and reflection on the two mixed Hom groups,
with the matching cylinder chosen as coordinate one in its endomorphisms. -/
structure ReflectedPair (P : Presentation) where
  opposite : Presentation
  compose : State opposite → State P → Int
  left (z : Int) (p : State opposite) (i : State P) : compose (MixedHom.scale _ z p) i=z*compose p i
  right (z : Int) (p : State opposite) (i : State P) : compose p (MixedHom.scale _ z i)=z*compose p i
  reflect : Bending P opposite

def ReflectedPair.pair (f : ReflectedPair P) : IntegralPair := ⟨P,f.opposite,f.compose,f.left,f.right⟩

noncomputable def Final (w : List Move) := (itinerary w).reverse

noncomputable def legNumber (w : List Move) := 2*(markedRoster w).items.length

/-- The integral inclusion is built by composing the integral reflected
steps. Naturality of the *full* colored composite is a theorem of
`IntegralStages`; the given `Stages` law only concerns a single step. -/
noncomputable def inclusionOf (w : List Move) {C : ColoredCategory}
    {law : LocalLaws C _ _ (localStep (ofWord w)) (admissible (ofWord w)) addEvent}
    (M : Stages law []) : State (M.hom (Final w)) := accumulate M _ (physical_path w) M.start

/-- Add a categorical trace on a prescribed object of an arbitrary
colored category. Its normalization is the product of its colored circles. -/
structure ClosingTrace (C : ColoredCategory) (x : C.Obj) (value : MuThree.Pigments.E) where
  trace : C.Hom x x → MuThree.Pigments.E
  linear : ∀ (a : MuThree.Pigments.E) (f : C.Hom x x), trace (@ColoredCategory.act C x x a f)=times a (trace f)
  negative : Bool
  ident : trace (C.ident x)=signedValue negative value

theorem ClosingTrace.unit_ident {C : ColoredCategory} {x : C.Obj} {value : E}
    (T : ClosingTrace C x value) (h : unit value) : unit (T.trace (C.ident x)) := by
  rw [T.ident]
  exact unit_signedValue T.negative h

theorem elementary_unit (w : List Move) {C : ColoredCategory}
    (L : LocalLaws C _ _ (localStep (ofWord w)) (admissible (ofWord w)) addEvent)
    (M : Stages L []) (B : Basis (M.hom (Final w)) 1) (T : ClosingTrace C (L.object (Final w)) (grayTrace w)) :
    (index (M.hom (Final w)) B (inclusionOf w M)).natAbs=1 := by
  have hu := T.unit_ident (gray_unit w)
  exact @IntegralStages.unit_index C (Event (ofWord w)) (List (Event (ofWord w))) (localStep (ofWord w))
    (admissible (ofWord w)) addEvent [] L M (Final w) (itinerary w) (physical_path w) B T.trace T.linear hu

/-- Ordinary category interpretations on the physical diagrams. `rank`
uses the coefficient of the actual mixed graph. `robert` resolves every
physical edge direction separately. `circle` evaluates the closure of the
actual matching, whose components are computed in `matching_circles`. -/
structure Interpretation (S : Spider) (E : PlanarEvaluation S) (w : List Move) where
  C : ColoredCategory
  colored : LocalLaws C _ _ (localStep (ofWord w)) (admissible (ofWord w)) addEvent
  integral : Stages colored []
  maps : ReflectedPair (integral.hom (Final w))
  rank : GradedRank maps.opposite (E.bracket (patch (basePattern (ofWord w)) (markedRoster w).items)) (legNumber w)
  closed : ClosingTrace C (colored.object (Final w)) (grayTrace w)
  robert : TermLaw _ (allOrientations w).items (fits w)
    (maps.compose (forward maps.reflect (inclusionOf w integral)) (inclusionOf w integral))

noncomputable def projectionOf {S E w} (F : Interpretation S E w) := forward F.maps.reflect (inclusionOf w F.integral)

theorem binary_full {S : Spider} {E : PlanarEvaluation S} (digons : DigonLaw.Rules E) (n : Nat) (hn : 4≤n)
    (F : Interpretation S E (wordFor n)) :
    FullAt F.maps.pair (inclusionOf (wordFor n) F.integral) (projectionOf F) n := by
  let w := wordFor n
  have mon := mixed_at_top S E digons w
  have deg : (legNumber w:Int)=2*(12+5*(w.count .A:Int)+3*(w.count .D:Int)) := by
    simp [legNumber,roster_count]
  have h := mon.2
  rw [←deg] at h
  have rawRank := F.rank.basis
  change Basis F.maps.opposite ((WebMu.Laurent.coeff (E.bracket (patch (basePattern (ofWord w)) (markedRoster w).items)) (legNumber w:Int)).toNat) at rawRank
  rw [h] at rawRank
  let B : Basis F.maps.opposite 1 := rawRank
  let A := pullBasis F.maps.reflect B
  have incl : (index (F.integral.hom (Final w)) A (inclusionOf w F.integral)).natAbs=1 :=
    elementary_unit w F.colored F.integral A F.closed
  have proj : index F.maps.opposite B (projectionOf F)=index (F.integral.hom (Final w)) A (inclusionOf w F.integral) := rfl
  exact full_of_indices F.maps.pair A B (inclusionOf w F.integral) (projectionOf F) n incl (proj ▸ incl) (measured n hn _ F.robert)

/-- Bounded faces, physical connectivity, minimality, census, matching,
and quantitative complexity of the large witnesses. -/
structure Geometry (n : Nat) : Prop where
  planar : Planar.SphereAssembly (core (ofWord (wordFor n)))
  exteriorInsertions : ∀ l : Leg (ofWord (wordFor n)), ∃ x, (MixedClosure.outerPort _ l).1=.rim x
  bipartite : ∀ a b : Node (ofWord (wordFor n)), Adjacent _ a b → Planar.openColor _ a≠Planar.openColor _ b
  exact : ∀ φ : IncidenceOrientation (ofWord (wordFor n)),
    totalOut (encode (wordFor n) φ).stars=totalReq (encode (wordFor n) φ).stars
  connected : ∀ u v : Node (ofWord (wordFor n)), Reach _ u v
  faces : ∀ z : WebSlot (ofWord (wordFor n)),
    Orbit (boundaryStep _ (marking (wordFor n))) z
      (first _ (positive _ (marking (wordFor n))) (.rim (rimStart (wordFor n)),.forward)) ∨
    ∃ k, Period (boundaryStep _ (marking (wordFor n))) z (2*k+6)
  selectedFaces : ∀ s x, webLabel (ofWord (wordFor n)) s=.selected x ↔
    Orbit (boundaryStep _ (marks (ofWord (wordFor n)))) s (representative _ x)
  erasedEdges : ∀ e : MaterialEdge (ofWord (wordFor n)), ¬erased e ↔ ∃ l, boundaryLeg e=some l
  redConnected : ∀ u v : NamedFree (ofWord (wordFor n)), Minimal.DirectedWalk (arrows (wordFor n)) u.val v.val
  redMinimal : ∀ (S : List FreeKey), S.Nodup → (∀ k∈S, validFree (ofWord (wordFor n)) k) →
    (∃ k : NamedFree (ofWord (wordFor n)), k.val∈S) → (∃ k : NamedFree (ofWord (wordFor n)), k.val∉S) →
    ∀ alt : List (FreeKey×FreeKey), alt.length=(arrows (wordFor n)).countP (Minimal.internalEdge S) →
      ¬∀ k∈S, quota k≤Minimal.outdegree alt k
  census : ∃ os : List (IncidenceOrientation (ofWord (wordFor n))), os.Nodup ∧ os.length=n ∧ ∀ φ, φ∈os ↔ ActualLevels _ φ
  pairing : ∀ l k : Leg (ofWord (wordFor n)), (l.1=k.1 ∧ l≠k) ↔ k=matching l
  legs : ∃ ends : List (Leg (ofWord (wordFor n))), ends.length≤16*((n-2).log2+1)-2 ∧ ∀ e, e∈ends
  faceBound : ∃ fs : List (FaceOrbit (ofWord (wordFor n))), fs.length≤756+588*(n-2).log2 ∧ ∀ f, f∈fs

theorem geometry (n : Nat) (hn : 4≤n) : Geometry n := by
  obtain ⟨census,selected,erased,paired⟩ := binary_web_census_and_matching n hn
  obtain ⟨legs,faces⟩ := physical_log_bounds n hn
  exact ⟨Planar.planar_core _,fun l => (Planar.outer_insertions _ l).1,fun _ _ h => Planar.bipartite _ h,Planar.exact_balance _,web_connected _,every_web_face _,selected,erased,sewn_red_strong _,sewn_red_minimal _,census,paired,legs,faces⟩

/-- All n, using the literal two small webs and the sewn dissection built
from the binary word for each n≥4. -/
theorem integer_pairings (S : Spider) (E : PlanarEvaluation S) (D : DigonLaw.Rules E)
    (binaryFoams : ∀ w, Interpretation S E w) (small : MuThree.SmallWebs.FoamInterpretation) (n : Nat) (hn : 2≤n) :
    (n=2 ∧ MuThree.SmallWebs.certified MuThree.SmallWebs.flower n=true ∧
      FullAt (small.hom MuThree.SmallWebs.flower) (small.i _) (small.p _) n) ∨
    (n=3 ∧ MuThree.SmallWebs.certified MuThree.SmallWebs.theta n=true ∧
      FullAt (small.hom MuThree.SmallWebs.theta) (small.i _) (small.p _) n) ∨
    (4≤n ∧ Geometry n ∧ let F := binaryFoams (wordFor n); FullAt F.maps.pair (inclusionOf (wordFor n) F.integral) (projectionOf F) n) := by
  obtain ⟨two,three⟩ := MuThree.SmallWebs.ring_and_theta small
  by_cases t : n=2
  · subst n; exact Or.inl ⟨rfl,MuThree.SmallWebs.flower_certificate,two⟩
  by_cases t' : n=3
  · subst n; exact Or.inr (Or.inl ⟨rfl,MuThree.SmallWebs.theta_certificate,three⟩)
  have large : 4≤n := by omega
  exact Or.inr (Or.inr ⟨large,geometry n large,binary_full D n large _⟩)

end MuThree.BinaryGeometry.IntegerPairings
