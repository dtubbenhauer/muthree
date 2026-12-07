import Applications.UniversalFoam
import Applications.BinaryFoamDegree

/-! Endpoint-only use of graded freeness for the binary pairing.
We first compose the universal elementary prefoams, then specialize their
ordinary and split deformations independently. -/
set_option maxHeartbeats 1100000
noncomputable section
namespace MuThree.Application.UniversalBinary
open BinaryRail BinaryGeometry BinaryGeometry.Cells BinaryGeometry.FoamSites BinaryGeometry.FoamColors
open BinaryGeometry.FoamMovie BinaryGeometry.IntegerPairings BinaryGeometry.Pairing
open BinaryGeometry.DigonLaw BinaryGeometry.Robert MixedHom FoamTrace Pigments PrismRungs UniversalFoam

def ranks {S : Spider} (E : PlanarEvaluation S) (w : List Move) (d : ℤ) : ℕ :=
  (WebMu.Laurent.coeff (E.bracket (patch (basePattern (ofWord w)) (markedRoster w).items)) ((legNumber w:ℤ)-d)).toNat

theorem closed_degrees {S : Spider} (E : PlanarEvaluation S) (D : Rules E) (w : List Move) :
    ranks E w 0=1 ∧ ∀d<0,ranks E w d=0 := by
  have m := mixed_at_top S E D w
  have b : (legNumber w:ℤ)=2*(12+5*(w.count .A:Int)+3*(w.count .D:Int)) := by simp [legNumber,roster_count]
  rw [←b] at m
  constructor
  · unfold ranks
    rw [sub_zero,m.2]
    rfl
  · intro d below
    unfold ranks
    rw [Prisms.zero_above _ m.1 (show (legNumber w:ℤ)<legNumber w-d by omega)]
    rfl

structure Diagrams (S : Spider) (E : PlanarEvaluation S) (w : List Move) where
  C : ColoredCategory
  localLaws : LocalLaws C _ _ (localStep (ofWord w)) (admissible (ofWord w)) addEvent
  universal : Movie localLaws [] BinaryFoamDegree.grade
  P : Presentation
  fiber : Terminal universal (Final w) (ranks E w) P
  pair : ReflectedPair P
  closed : ClosingTrace C (localLaws.object (Final w)) (grayTrace w)

def raw {S E w} (D : Diagrams S E w) :=
  stack D.universal (itinerary w) (physical_path w) D.universal.start

def inc {S E w} (D : Diagrams S E w) := D.fiber.ordinary (raw D)
def proj {S E w} (D : Diagrams S E w) := forward D.pair.reflect (inc D)

theorem generates {P : Presentation} {r : ℕ} (b : MixedHom.Basis P r) (rk : r=1)
    (j : Fin r) (x : State P) (u : (b.coord x j).natAbs=1) : Generates P x := by
  subst r
  have o : j=0 := Subsingleton.elim _ _
  rw [o] at u
  exact primitive_generates P b x u

theorem primitive {S : Spider} {E : PlanarEvaluation S} (D : Rules E) (w : List Move)
    (F : Diagrams S E w) : Generates F.P (inc F) ∧ Generates F.pair.opposite (proj F) := by
  obtain ⟨one,above⟩ := closed_degrees E D w
  have close : Pigments.unit (F.closed.trace (F.C.ident _)) := F.closed.unit_ident (gray_unit w)
  have u := terminal_index F.universal F.fiber above one (itinerary w) (physical_path w)
    (BinaryFoamDegree.movie_grade w) F.closed.trace F.closed.linear close
  have gen := generates F.fiber.ordinaryBasis one ⟨0,by omega⟩ (inc F) u
  refine ⟨gen,?_⟩
  intro y
  obtain ⟨z,h⟩ := gen (backward F.pair.reflect y)
  exact ⟨z,by simpa [proj,forward_backward,forward_scale] using congrArg (forward F.pair.reflect) h⟩

theorem binary_full {S : Spider} {E : PlanarEvaluation S} (D : Rules E) (n : ℕ) (hn : 4≤n)
    (F : Diagrams S E (wordFor n))
    (robert : TermLaw _ (allOrientations (wordFor n)).items (fits _) (F.pair.compose (proj F) (inc F))) :
    FullAt F.pair.pair (inc F) (proj F) n := by
  obtain ⟨ig,pg⟩ := primitive D (wordFor n) F
  have val := measured n hn _ robert
  let m := F.pair.pair.scalar (proj F) (inc F)
  have eqn : m=(n:ℤ) ∨ m= -(n:ℤ) := by change m.natAbs=n at val;omega
  refine ⟨ig,pg,val,?_⟩
  intro v
  constructor
  · rintro ⟨p,i,rfl⟩
    obtain ⟨a,rfl⟩ := pg p
    obtain ⟨b,rfl⟩ := ig i
    change (n:ℤ)∣F.pair.compose (MixedHom.scale _ a (proj F)) (MixedHom.scale _ b (inc F))
    rw [F.pair.left,F.pair.right]
    change (n:ℤ)∣a*(b*m)
    rcases eqn with h|h
    · exact ⟨a*b,by rw [h];ring⟩
    · exact ⟨-(a*b),by rw [h];ring⟩
  · rintro ⟨a,rfl⟩
    rcases eqn with h|h
    · exact ⟨scale _ a (proj F),inc F,by rw [F.pair.pair.left,show F.pair.pair.scalar (proj F) (inc F)=m from rfl,h,mul_comm]⟩
    · exact ⟨scale _ (-a) (proj F),inc F,by rw [F.pair.pair.left,show F.pair.pair.scalar (proj F) (inc F)=m from rfl,h,neg_mul_neg,mul_comm]⟩

/-- All n including the two literal small graphs. Intermediate diagrams in
the binary case are universal at every stage, with no lift assumed for
an arbitrary ordinary intermediate state. -/
theorem integer_pairings (S : Spider) (E : PlanarEvaluation S) (D : Rules E)
    (F : ∀w, Diagrams S E w)
    (robert : ∀w, TermLaw _ (allOrientations w).items (fits w) ((F w).pair.compose (proj (F w)) (inc (F w))))
    (small : SmallWebs.FoamInterpretation) (n : ℕ) (hn : 2≤n) :
    (n=2 ∧ SmallWebs.certified SmallWebs.flower n=true ∧ FullAt (small.hom SmallWebs.flower) (small.i _) (small.p _) n) ∨
    (n=3 ∧ SmallWebs.certified SmallWebs.theta n=true ∧ FullAt (small.hom SmallWebs.theta) (small.i _) (small.p _) n) ∨
    (4≤n ∧ Geometry n ∧ FullAt (F (wordFor n)).pair.pair (inc _) (proj _) n) := by
  obtain ⟨two,three⟩ := SmallWebs.ring_and_theta small
  by_cases h : n=2
  · subst n; exact Or.inl ⟨rfl,SmallWebs.flower_certificate,two⟩
  by_cases h : n=3
  · subst n; exact Or.inr (Or.inl ⟨rfl,SmallWebs.theta_certificate,three⟩)
  have large : 4≤n := by omega
  exact Or.inr (Or.inr ⟨large,geometry n large,binary_full D n large _ (robert _)⟩)

end MuThree.Application.UniversalBinary
