import Applications.FlagOrbitRoute
import Applications.RectangleOrbits

/-! Coordinates of the two partial flags on a crossing interval module.
The intersection is computed as an actual intersection of two coordinate
subspaces. Orbit identification uses the dimensions of these intersections
and the closure order of flag orbits, independently of coefficients. -/
noncomputable section
namespace MuThree.Application.FlagIntervalSupport
open FlagKwon FlagKwonCoordinates FlagOrbitRoute FlagLongest PermutationRank
open scoped BigOperators

def subspace (K : Type) [Field K] {ι : Type} (P : ι→Prop) : Submodule K (ι→K) where
  carrier:={v | ∀i,¬P i → v i=0}
  zero_mem':=by simp
  add_mem':=by intro v w h g i e; simp [h i e,g i e]
  smul_mem':=by intro a v h i e; simp [h i e]

def coordinates (K : Type) [Field K] {ι : Type} (P : ι→Prop) :
    subspace K P ≃ₗ[K] ({i // P i}→K) := by
  classical
  refine { toFun:=fun v i=>v.val i
           invFun:=fun f=>⟨fun i=>if h:P i then f ⟨i,h⟩ else 0,?_⟩
           left_inv:=?_,right_inv:=?_,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
  · intro i h; simp [h]
  · intro x;ext i;by_cases h:P i
    · simp [h]
    · simp [h,x.property i h]
  · intro x;funext i;simp [i.property]

theorem inf (K : Type) [Field K] {ι : Type} (P Q : ι→Prop) :
    subspace K P ⊓ subspace K Q=subspace K (fun i=>P i ∧ Q i) := by
  ext v
  change ((∀i,¬P i → v i=0) ∧ (∀i,¬Q i → v i=0)) ↔ ∀i,¬(P i ∧ Q i) → v i=0
  constructor
  · rintro ⟨p,q⟩ i h
    by_cases hp:P i
    · exact q i (fun hq=>h ⟨hp,hq⟩)
    · exact p i hp
  · intro h;exact ⟨fun i hp=>h i (fun both=>hp both.1),fun i hq=>h i (fun both=>hq both.2)⟩

def left (cs : List (ℕ×ℕ)) (a : ℕ) (i : Fin cs.length) := cs[i].1≤a
def right (r : ℕ) (cs : List (ℕ×ℕ)) (b : ℕ) (i : Fin cs.length) := flip r cs[i].2≤b

theorem count_positions {α : Type} (l : List α) (P : α→Prop) [DecidablePred P] :
    Fintype.card {i : Fin l.length // P l[i]}=l.countP (fun x=>decide (P x)) := by
  classical
  rw [Fintype.card_subtype]
  simp only [Finset.card_filter]
  rw [←Fin.sum_ofFn]
  have count (xs : List α) : (xs.map (fun x=>if P x then 1 else 0)).sum=xs.countP (fun x=>decide (P x)) := by
    induction xs with
    | nil => rfl
    | cons h t ih => by_cases ok:P h <;> simp [ok,ih,Nat.add_comm]
  rw [←count]
  congr 1
  exact List.ext_getElem (by simp) (fun _ _ _=>by simp)

theorem intersections (K : Type) [Field K] (r : ℕ) (cs : List (ℕ×ℕ)) (a b : ℕ) :
    Module.finrank K (subspace K (left cs a) ⊓ subspace K (right r cs b) :
      Submodule K (Fin cs.length→K))=CDF (cs.map (changeRight r)) a b := by
  classical
  rw [inf,(coordinates K _).finrank_eq,Module.finrank_pi]
  let result:=count_positions cs (fun z=>z.1≤a ∧ flip r z.2≤b)
  simp only [CDF,List.countP_map,Function.comp_def,changeRight,left,right]
  have changeInst {α : Type} (f g : Fintype α) : @Fintype.card α f = @Fintype.card α g :=
    congrArg (@Fintype.card α) (Subsingleton.elim f g)
  exact (changeInst _ _).trans result

def datum {r d} {T : Rectangle r d} (N : Native T) (q : Labels.Root (2*r)) :=
  N.copies.count (q.first,q.last)

theorem injective_arrows {r d} {T : Rectangle r d} (N : Native T) {K : Type} [Field K]
    {β : ℕ→ℕ} (A : Labels.OrbitRep K r β (datum N)) : Labels.InOpen A := by
  have inside (j : Labels.Copies (datum N)) : Labels.active (Labels.copyInterval (datum N) j) r := by
    have nonzero : 0<N.copies.count (j.1.first,j.1.last) := Nat.zero_lt_of_lt j.2.isLt
    have h:=N.endpoints _ (List.count_pos_iff.mp nonzero)
    exact ⟨h.2.1,show r≤j.1.last-1 by omega⟩
  intro a b ed bounds x y eq
  apply (A.vertex a).injective
  apply Labels.all_arrows_injective K _ r inside a b ed
  rw [←A.intertwines a b ed bounds,←A.intertwines a b ed bounds,eq]

variable {J : Type} [DecidableEq J] {D r d : ℕ} {O : Orbits J D}

/-- General classification of pairs of flags by their intersection ranks.
The last two fields give closure of full-flag orbits in northwest ranks
and continuity of the dense right-refinement on the left-orbit order. -/
structure FlagRanks (O : Orbits J D) (r : ℕ) where
  leftArm : Arm D r
  rightArm : Arm D r
  partialRank : O.flags→ℕ→ℕ→ℕ
  ranks_injective : Function.Injective partialRank
  forget_rank (s : O.right) (a b : ℕ) :
    rank (O.firstFlag s) (rightArm.cut b) (leftArm.cut a)=partialRank (O.leftFlags.forget (O.rightFlags.forget s)) a b
  closure (s t : O.right) : O.rightFlags.closure s t → Bruhat (O.firstFlag s) (O.firstFlag t)
  liftClosure (s t : O.left) : O.leftFlags.closure s t → O.rightFlags.closure (O.rightFlags.dense s) (O.rightFlags.dense t)

theorem dense_max (F : FlagRanks O r) (c : O.flags) :
    Maximal F.rightArm.cuts F.leftArm.cuts (O.firstFlag (O.rightFlags.dense (O.leftFlags.dense c))) := by
  intro v same
  let q:=O.firstFlag.symm v
  have project : O.leftFlags.forget (O.rightFlags.forget q)=c := by
    apply F.ranks_injective
    funext a b
    have h:=same _ ⟨b,rfl⟩ _ ⟨a,rfl⟩
    rw [←F.forget_rank q,show O.firstFlag q=v by simp [q]]
    rw [h,F.forget_rank,O.rightFlags.section_,O.leftFlags.section_]
  have leftOrd:=O.leftFlags.denseOpen (O.rightFlags.forget q)
  rw [project] at leftOrd
  have e:=F.closure _ _ (F.liftClosure _ _ leftOrd)
  have b:=F.closure _ _ (O.rightFlags.denseOpen q)
  intro a s
  have result:=(e a s).trans (b a s)
  simpa [q] using result

/-- A change of basis of both coordinate flags induces the displayed
linear equivalence on each intersection. This is the uniform interval
representative of the native Kato--Kwon orbit, before any choice of p. -/
structure Frame {T : Rectangle r d} (N : Native T) (F : FlagRanks O r) (i : J) where
  K : Type
  [field : Field K]
  beta : ℕ→ℕ
  rep : Labels.OrbitRep K r beta (datum N)
  openStratum : Labels.InOpen rep → O.visible i
  leftPlane (c : O.flags) (a : ℕ) : Submodule K (Fin D→K)
  rightPlane (c : O.flags) (b : ℕ) : Submodule K (Fin D→K)
  rank (c a b) : F.partialRank c a b=Module.finrank K (leftPlane c a ⊓ rightPlane c b : Submodule K (Fin D→K))
  basis : (Fin D→K) ≃ₗ[K] (Fin N.copies.length→K)
  leftBasis (h : O.visible i) (a : ℕ) : (leftPlane (O.frames ⟨i,h⟩) a).map basis.toLinearMap=subspace K (left N.copies a)
  rightBasis (h : O.visible i) (b : ℕ) : (rightPlane (O.frames ⟨i,h⟩) b).map basis.toLinearMap=subspace K (right r N.copies b)
attribute [instance] Frame.field

def Frame.coordinate {T : Rectangle r d} {N : Native T} {F : FlagRanks O r} {i : J}
    (G : Frame N F i) (h : O.visible i) (a b : ℕ) :
    (G.leftPlane (O.frames ⟨i,h⟩) a ⊓ G.rightPlane (O.frames ⟨i,h⟩) b : Submodule G.K (Fin D→G.K)) ≃ₗ[G.K]
      (subspace G.K (left N.copies a) ⊓ subspace G.K (right r N.copies b) :
        Submodule G.K (Fin N.copies.length→G.K)) :=
  G.basis.ofSubmodules _ _ (by rw [Submodule.map_inf G.basis.toLinearMap G.basis.injective,G.leftBasis,G.rightBasis])

def geometricOrbit {T : Rectangle r d} {N : Native T} {F : FlagRanks O r} {i : J}
    (G : Frame N F i) : Orbit T D where
  left:=F.leftArm
  right:=F.rightArm
  w:=permutation O ⟨i,G.openStratum (injective_arrows _ G.rep)⟩
  maximal:=dense_max F _
  data:=N
  grid a b:=by
    let h:=G.openStratum (injective_arrows _ G.rep)
    change rank (O.firstFlag _) _ _=_
    rw [F.forget_rank,O.rightFlags.section_,O.leftFlags.section_,G.rank,(G.coordinate h a b).finrank_eq]
    exact intersections G.K _ _ a b

/-- RSK makes the actual dense geometric orbit independent of every
choice of frames, orbit representatives, partial-flag bases and prime. -/
theorem same_orbit (R : Schensted) {T : Rectangle r d} (U V : Orbit T D) : U.w=V.w :=
  R.inverse _ _ ((arrays T U R).1.trans (arrays T V R).1.symm)

end MuThree.Application.FlagIntervalSupport
