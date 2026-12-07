import Applications.UniversalBinary
import MuThree.RedPigmentMovie

/-! Lemma 3D.1 with its unrestricted quantifier. The inputs are the
paired exact red graph, the long/short incidence and its bipartition,
the reduced matching, and the mixed leading-degree hypothesis. The
calculation constructs a colored operation for every red edge, gray
pair and cap, and uses universal lifts at the terminal degree only. -/
noncomputable section
namespace MuThree.Application.RedGenerators
open RedGrading RedPigmentMovie Pigments FoamTrace MixedHom BinaryGeometry.FoamMovie
open BinaryGeometry.IntegerPairings BinaryGeometry.Pairing UniversalFoam

variable {G : RedGrading.Graph} (D : Drawing G)

include D in
theorem movie_degree : ((events G).map grade).sum=0 := by
  let ds := fun (v : Fin G.v)=>(List.finRange (grayPairs G v)).map (RedPigmentMovie.Event.digon v)
  have d (v : Fin G.v) : ((ds v).map grade).sum=(grayPairs G v:ℤ) := by
    simp [ds,List.map_map,Function.comp_def,grade]
  have dig (xs : List (Fin G.v)) : ((xs.flatMap ds).map grade).sum=((xs.map (grayPairs G)).sum:ℤ) := by
    induction xs with
    | nil => rfl
    | cons v xs ih => simp [d,ih]
  have atDig:=dig (List.finRange G.v)
  have exact:=degree_adjustment G D.paired D.exact
  change ((((List.finRange G.e).map RedPigmentMovie.Event.red++(List.finRange G.v).flatMap ds++
    (List.finRange G.v).map RedPigmentMovie.Event.cap).map grade).sum)=0
  simp only [List.map_append,List.sum_append,atDig,List.map_map,Function.comp_def,grade]
  simp at exact ⊢;omega

def ranks (br : WebMu.Laurent) (arcs : Nat) (d : ℤ) := (WebMu.Laurent.coeff br (2*(arcs:ℤ)-d)).toNat

theorem monic_degrees (br : WebMu.Laurent) (arcs : Nat) (top : Prisms.Monic br (2*(arcs:ℤ))) :
    ranks br arcs 0=1 ∧ ∀d<0,ranks br arcs d=0 := by
  constructor
  · unfold ranks;rw [sub_zero,top.2];rfl
  · intro d neg;unfold ranks;rw [Prisms.zero_above _ top.1 (show 2*(arcs:ℤ)<2*arcs-d by omega)];rfl

/-- Interpret elementary local steps in the split foam theory, their
universal counterparts, and their terminal ordinary specialized Hom.
No integral index, prechosen pigment coloring, or completed evaluation
is supplied. `br` is the mixed bracket of the marked web and matching. -/
structure Foams (br : WebMu.Laurent) where
  C : ColoredCategory
  localLaws : LocalLaws C (Event G) (List (Event G)) (colorStep D) ready push
  universal : Movie localLaws [] grade
  P : Presentation
  terminal : Terminal universal (events G).reverse (ranks br D.arcs) P
  pair : ReflectedPair P
  closed : ClosingTrace C (localLaws.object (events G).reverse) (evaluation (List.replicate D.arcs (.circle .zeta)))

variable {br : WebMu.Laurent} (F : Foams D br)

def raw := UniversalFoam.stack F.universal (events G) (path G) F.universal.start

def inc := F.terminal.ordinary (raw D F)

def proj := forward F.pair.reflect (inc D F)

/-- The endpoint proof only uses the coefficients at and strictly above
the boundary degree, so it applies to every sparse representative. -/
theorem generators_of_degrees (one : ranks br D.arcs 0=1) (above:∀d<0,ranks br D.arcs d=0) :
    Generates F.P (inc D F) ∧ Generates F.pair.opposite (proj D F) := by
  have closed : unit (F.closed.trace (F.C.ident _)) := F.closed.unit_ident (unit_evaluation _)
  have u:=terminal_index F.universal F.terminal above one (events G) (path G) (movie_degree D)
    F.closed.trace F.closed.linear closed
  have ig:=UniversalBinary.generates F.terminal.ordinaryBasis one ⟨0,by omega⟩ (inc D F) u
  refine ⟨ig,?_⟩
  intro y
  obtain ⟨a,h⟩:=ig (backward F.pair.reflect y)
  exact ⟨a,by simpa [proj,forward_backward,forward_scale] using congrArg (forward F.pair.reflect) h⟩

/-- The primitive generators in both directions for every red graph
satisfying the geometric, exactness and bracket hypotheses at 3D.1. -/
theorem generators (top : Prisms.Monic br (2*(D.arcs:ℤ))) :
    Generates F.P (inc D F) ∧ Generates F.pair.opposite (proj D F) :=
  generators_of_degrees D F (monic_degrees br D.arcs top).1 (monic_degrees br D.arcs top).2

end MuThree.Application.RedGenerators
