import Applications.FlagIntervalSupport
import Applications.FlagOrbitConstruction

/-! Frame-bundle coordinates of the single-sink type-A representation. Each
repeated interval contributes its own numbered copy. All inward composites
in the chosen quiver representative are conjugated by the same sink basis. -/
noncomputable section
namespace MuThree.Application.FlagFrameCoordinates
open FlagKwon FlagKwonCoordinates FlagIntervalSupport Labels
variable {r d D : ℕ} {T : Rectangle r d}
local instance (n : ℕ) : DecidableEq (Root n) := Classical.decEq _
local instance (q : Interval) (a : ℕ) : Decidable (active q a) := by unfold active;infer_instance
private theorem root_ext {n} {a b : Root n} (h : a.first=b.first) (g : a.last=b.last) : a=b := by
  cases a;cases b;simp_all

def root (N : Native T) (i : Fin N.copies.length) : Root (2*r) :=
  let e:=N.endpoints N.copies[i] (List.getElem_mem _)
  ⟨N.copies[i].1,N.copies[i].2,e.1,by omega,e.2.2.2⟩

private theorem root_eq (N : Native T) (i : Fin N.copies.length) (q : Root (2*r)) :
    root N i=q ↔ N.copies[i]=(q.first,q.last) := by
  constructor
  · intro e
    exact Prod.ext (congrArg Root.first e) (congrArg Root.last e)
  · intro e
    have lo := congrArg Prod.fst e
    have hi := congrArg Prod.snd e
    exact root_ext lo hi

private theorem root_multiplicity (N : Native T) (q : Root (2*r)) :
    Fintype.card {i : Fin N.copies.length // root N i=q}=datum N q := by
  classical
  rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun i=>root_eq N i q))]
  calc
    _ = N.copies.countP (fun z=>decide (z=(q.first,q.last))) := count_positions N.copies _
    _ = _ := by
      rw [datum,List.count_eq_countP]
      congr 1
      funext z
      apply Bool.eq_iff_iff.mpr
      simp

/-- List position ↔ a Gabriel interval and its multiplicity index. -/
def locate (N : Native T) : Fin N.copies.length ≃ Copies (datum N) :=
  (Equiv.sigmaFiberEquiv (root N)).symm.trans
    (Equiv.sigmaCongrRight (fun q=>Fintype.equivFinOfCardEq (root_multiplicity N q)))
@[simp] theorem locate_root (N : Native T) (i : Fin N.copies.length) : (locate N i).1=root N i := rfl

theorem all_cross (N : Native T) (q : Copies (datum N)) : active (copyInterval (datum N) q) r := by
  have h:=N.endpoints (q.1.first,q.1.last) (List.count_pos_iff.mp (Nat.zero_lt_of_lt q.2.isLt))
  exact ⟨h.2.1,by change r≤q.1.last-1;omega⟩

def sinkPositions (N : Native T) : Fin N.copies.length ≃ At (copyInterval (datum N)) r :=
  (locate N).trans (Equiv.subtypeUnivEquiv (all_cross N)).symm

def reindex {ι κ K : Type} [Field K] (e : ι≃κ) : (κ→K) ≃ₗ[K] (ι→K) where
  toFun f i:=f (e i)
  invFun f k:=f (e.symm k)
  left_inv _:=by ext;simp
  right_inv _:=by ext;simp
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

variable {K : Type} [Field K] {β : ℕ→ℕ}
def sinkBasis (N : Native T) (A : OrbitRep K r β (datum N)) :
    (Fin (β r)→K) ≃ₗ[K] (Fin N.copies.length→K) :=
  (A.vertex r).trans (reindex (sinkPositions N))

/-- A directed path towards this sink, carrying the legal quiver-vertex
bounds needed for the actual orbit representative's intertwining equations. -/
inductive Path (r : ℕ) : ℕ→ℕ→Type
  | nil (a) : Path r a a
  | step {a b c} (dir : toward r a b) (bounds : 1≤a ∧ a<2*r ∧ 1≤b ∧ b<2*r)
      (rest : Path r b c) : Path r a c

def fromLeft {a : ℕ} (ha : 1≤a) (bound : a≤r) : Path r a r :=
  if h : a=r then (by subst a;exact Path.nil r) else
    .step (b:=a+1) (.inl ⟨by omega,rfl⟩) (by omega) (fromLeft (by omega) (by omega))
termination_by r-a

def fromRight {a : ℕ} (hr : 0<r) (ha : r≤a) (bound : a<2*r) : Path r a r :=
  if h : a=r then (by subst a;exact Path.nil r) else
    .step (b:=a-1) (.inr ⟨by omega,by omega⟩) (by omega) (fromRight hr (by omega) (by omega))
termination_by a-r

def evaluate (A : OrbitRep K r β (datum (T:=T) N)) : {a b:ℕ}→Path r a b →
    (Fin (β a)→K) →ₗ[K] (Fin (β b)→K)
  | _,_,.nil _=>LinearMap.id
  | _,_,.step (a:=a) (b:=b) _ _ rest => (evaluate A rest).comp (A.arrow a b)

private theorem coordinates_path (N : Native T) (A : OrbitRep K r β (datum N)) {a b} (P : Path r a b)
    (x : Fin (β a)→K) :
    A.vertex b (evaluate A P x)=arrowMap K (copyInterval (datum N)) a b (A.vertex a x) := by
  induction P with
  | nil a =>
    ext i
    change A.vertex a x i=if h : active (copyInterval (datum N) i.val) a then A.vertex a x ⟨i.val,h⟩ else 0
    simp [i.property]
  | @step a m b dir good rest ih =>
    rw [show evaluate A (.step dir good rest) x = evaluate A rest (A.arrow a m x) from rfl,ih,A.intertwines _ _ dir good]
    ext i
    let q := i.val
    change (if h : active (copyInterval (datum N) q) m then (if j : active (copyInterval (datum N) q) a then A.vertex a x ⟨q,j⟩ else 0) else 0) =
      (if j : active (copyInterval (datum N) q) a then A.vertex a x ⟨q,j⟩ else 0)
    by_cases start : active (copyInterval (datum N) q) a
    · have mid : active (copyInterval (datum N) q) m := persists (all_cross N q) dir start
      simp [start,mid]
    · simp [start]

theorem at_position (N : Native T) (A : OrbitRep K r β (datum N)) {a} (P : Path r a r)
    (x : Fin (β a)→K) (i : Fin N.copies.length) :
    sinkBasis N A (evaluate A P x) i=
      if h : active (copyInterval (datum N) (locate N i)) a
      then A.vertex a x ⟨locate N i,h⟩ else 0 := by
  change A.vertex r (evaluate A P x) (sinkPositions N i)=_
  rw [coordinates_path]
  rfl

theorem path_range (N : Native T) (A : OrbitRep K r β (datum N)) {a} (P : Path r a r) :
    (LinearMap.range (evaluate A P)).map (sinkBasis N A).toLinearMap =
      subspace K (fun i=>active (copyInterval (datum N) (locate N i)) a) := by
  ext f
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩ i off
    exact (at_position N A P x i).trans (dif_neg off)
  · intro hf
    let small := fun q : At (copyInterval (datum N)) a=>f ((locate N).symm q.val)
    let x := (A.vertex a).symm small
    refine ⟨_,⟨x,rfl⟩,?_⟩
    funext i
    change sinkBasis N A (evaluate A P x) i=f i
    rw [at_position]
    split_ifs with h
    · simp [x,small]
    · exact (hf i h).symm

theorem active_left (N : Native T) (i : Fin N.copies.length) {a : ℕ} (h : a≤r) :
    active (copyInterval (datum N) (locate N i)) a ↔ left N.copies a i := by
  change (N.copies[i].1≤a ∧ a≤N.copies[i].2-1) ↔ N.copies[i].1≤a
  have := N.endpoints N.copies[i] (List.getElem_mem _)
  omega

theorem active_right (N : Native T) (i : Fin N.copies.length) {b : ℕ} (h : b≤r) :
    active (copyInterval (datum N) (locate N i)) (2*r-b) ↔ right r N.copies b i := by
  change (N.copies[i].1≤2*r-b ∧ 2*r-b≤N.copies[i].2-1) ↔ 2*r+1-N.copies[i].2≤b
  have := N.endpoints N.copies[i] (List.getElem_mem _)
  omega

def leftImage (N : Native T) (A : OrbitRep K r β (datum N)) (a : ℕ) : Submodule K (Fin (β r)→K) :=
  if zero : a=0 then ⊥ else if inside : a<r then
    LinearMap.range (evaluate A (fromLeft (show 1≤a by omega) inside.le)) else ⊤

def rightImage (N : Native T) (A : OrbitRep K r β (datum N)) (b : ℕ) : Submodule K (Fin (β r)→K) :=
  if zero : b=0 then ⊥ else if inside : b<r then
    LinearMap.range (evaluate A (fromRight (r:=r) (a:=2*r-b) (by omega) (by omega) (by omega))) else ⊤

private theorem absent {α : Type} (K : Type) [Field K] (p : α→Prop) (h : ∀i,¬p i) :
    subspace K p=⊥ := by
  apply le_antisymm _ bot_le
  intro f hf
  change f=0
  funext i;exact hf i (h i)

private theorem full {α : Type} (K : Type) [Field K] (p : α→Prop) (h : ∀i,p i) :
    subspace K p=⊤ := by
  apply top_unique
  intro f _ i off
  exact (off (h i)).elim

theorem left_basis (N : Native T) (A : OrbitRep K r β (datum N)) (a : ℕ) :
    (leftImage N A a).map (sinkBasis N A).toLinearMap=subspace K (left N.copies a) := by
  by_cases zero : a=0
  · subst a
    rw [leftImage,dif_pos rfl,Submodule.map_bot,absent]
    intro i
    have := (N.endpoints N.copies[i] (List.getElem_mem _)).1
    change ¬N.copies[i].1≤0; omega
  by_cases h : a<r
  · rw [leftImage,dif_neg zero,dif_pos h,path_range]
    congr 1
    funext i
    exact propext (active_left N i h.le)
  · rw [leftImage,dif_neg zero,dif_neg h,Submodule.map_top,show LinearMap.range (sinkBasis N A).toLinearMap=⊤ from LinearMap.range_eq_top.mpr (sinkBasis N A).surjective,full]
    intro i
    have := (N.endpoints N.copies[i] (List.getElem_mem _)).2.1
    change N.copies[i].1≤a;omega

theorem right_basis (N : Native T) (A : OrbitRep K r β (datum N)) (b : ℕ) :
    (rightImage N A b).map (sinkBasis N A).toLinearMap=subspace K (right r N.copies b) := by
  by_cases zero : b=0
  · subst b
    rw [rightImage,dif_pos rfl,Submodule.map_bot,absent]
    intro i
    have := (N.endpoints N.copies[i] (List.getElem_mem _)).2.2.2
    change ¬2*r+1-N.copies[i].2≤0;omega
  by_cases h : b<r
  · rw [rightImage,dif_neg zero,dif_pos h,path_range]
    congr 1
    funext i
    exact propext (active_right N i h.le)
  · rw [rightImage,dif_neg zero,dif_neg h,Submodule.map_top,show LinearMap.range (sinkBasis N A).toLinearMap=⊤ from LinearMap.range_eq_top.mpr (sinkBasis N A).surjective,full]
    intro i
    have := (N.endpoints N.copies[i] (List.getElem_mem _)).2.2.1
    change 2*r+1-N.copies[i].2≤b;omega

/-- The cumulative flag dimensions are taken with multiplicities in the
literal interval list; all copies remain separate in the sink coordinate space. -/
theorem left_dimension (N : Native T) (A : OrbitRep K r β (datum N)) (a : ℕ) :
    Module.finrank K (leftImage N A a)=N.copies.countP (fun z=>z.1≤a) := by
  classical
  have eq := ((sinkBasis N A).ofSubmodules _ _ (left_basis N A a)).finrank_eq
  rw [eq,(coordinates K _).finrank_eq,Module.finrank_pi]
  let e : {i : Fin N.copies.length // left N.copies a i} ≃
      {i : Fin N.copies.length // N.copies[i].1≤a} := Equiv.refl _
  exact (Fintype.card_congr e).trans (count_positions N.copies (fun z=>z.1≤a))

theorem right_dimension (N : Native T) (A : OrbitRep K r β (datum N)) (b : ℕ) :
    Module.finrank K (rightImage N A b)=N.copies.countP (fun z=>flip r z.2≤b) := by
  classical
  have eq := ((sinkBasis N A).ofSubmodules _ _ (right_basis N A b)).finrank_eq
  rw [eq,(coordinates K _).finrank_eq,Module.finrank_pi]
  let e : {i : Fin N.copies.length // right r N.copies b i} ≃
      {i : Fin N.copies.length // flip r N.copies[i].2≤b} := Equiv.refl _
  exact (Fintype.card_congr e).trans (count_positions N.copies (fun z=>flip r z.2≤b))

variable {J : Type} [DecidableEq J] {O : FlagOrbitRoute.Orbits J D}

/-- A frame-bundle representative consists of the two ordinary partial
flags in a fixed common ambient space. Its defining orbit has precisely
the image flags of the arrow composites in that representative, under a
single central-space frame. No interval-basis or multiplicity identity is
supplied by this structure. -/
structure ImageFlags (N : Native T) (A : OrbitRep K r β (datum N)) (F : FlagRanks O r) (i : J) where
  visible : InOpen A → O.visible i
  basisAtSink : (Fin D→K) ≃ₗ[K] (Fin (β r)→K)
  leftPlane (c : O.flags) (a : ℕ) : Submodule K (Fin D→K)
  rightPlane (c : O.flags) (b : ℕ) : Submodule K (Fin D→K)
  ranks (c a b) : F.partialRank c a b=Module.finrank K
    (leftPlane c a ⊓ rightPlane c b : Submodule K (Fin D→K))
  leftImageAt (h : O.visible i) (a : ℕ) :
    (leftPlane (O.frames ⟨i,h⟩) a).map basisAtSink.toLinearMap=leftImage N A a
  rightImageAt (h : O.visible i) (b : ℕ) :
    (rightPlane (O.frames ⟨i,h⟩) b).map basisAtSink.toLinearMap=rightImage N A b

/-- Construct the common interval basis and the two independent images
required by the geometric orbit route. This construction applies
simultaneously to all arm positions of a single flag orbit. -/
def frame (N : Native T) (A : OrbitRep K r β (datum N)) {F : FlagRanks O r} {i : J}
    (P : ImageFlags N A F i) : Frame N F i where
  K:=K
  beta:=β
  rep:=A
  openStratum:=P.visible
  leftPlane:=P.leftPlane
  rightPlane:=P.rightPlane
  rank:=P.ranks
  basis:=P.basisAtSink.trans (sinkBasis N A)
  leftBasis h a:=by
    change (P.leftPlane _ _).map ((sinkBasis N A).toLinearMap.comp P.basisAtSink.toLinearMap)=_
    rw [Submodule.map_comp,P.leftImageAt,left_basis]
  rightBasis h b:=by
    change (P.rightPlane _ _).map ((sinkBasis N A).toLinearMap.comp P.basisAtSink.toLinearMap)=_
    rw [Submodule.map_comp,P.rightImageAt,right_basis]
end MuThree.Application.FlagFrameCoordinates
namespace MuThree.Application.FlagFrameCoordinates
open FlagKwon FlagKwonCoordinates FlagIntervalSupport FlagOrbitConstruction
variable {r d D : ℕ} {T : Rectangle r d}

private theorem permuted_cut (f : Fin D→ℕ) (e : Equiv.Perm (Fin D)) (a : ℕ) :
    cut (f∘e) a=cut f a := by
  classical
  simp only [cut,Finset.card_filter]
  apply Fintype.sum_equiv e
  intro i
  rfl

/-- Both margin ranks of the combinatorially constructed orbit count the
original endpoint copies. Empty flag increments are included. -/
theorem orbit_left_cut (N : Native T) (size : N.copies.length=D) (a : ℕ) :
    (orbit N size).left.cut a=N.copies.countP (fun z=>z.1≤a) := by
  let L:=fun i=>(cell N size i).1
  let R:=fun i=>(cell N size i).2
  change cut (L ∘ leftOrder L R) a=_
  rw [permuted_cut,cut,←count_positions N.copies (fun z=>z.1≤a),Fintype.card_subtype,Finset.card_filter,Finset.card_filter]
  apply Fintype.sum_equiv (finCongr size.symm)
  intro i
  rfl

theorem orbit_right_cut (N : Native T) (size : N.copies.length=D) (b : ℕ) :
    (orbit N size).right.cut b=N.copies.countP (fun z=>flip r z.2≤b) := by
  let L:=fun i=>(cell N size i).1
  let R:=fun i=>(cell N size i).2
  change cut (R ∘ rightOrder L R) b=_
  rw [permuted_cut,cut,←count_positions N.copies (fun z=>flip r z.2≤b),Fintype.card_subtype,Finset.card_filter,Finset.card_filter]
  apply Fintype.sum_equiv (finCongr size.symm)
  intro i
  rfl

/-- The native permutation is independent of a geometrical flag's choices
of order on equal-endpoint copies and all frame-bundle bases. This version
uses the two marginal counts, the full grid, and maximality alone. -/
theorem geometric_eq_native (N : Native T) (size : N.copies.length=D) (A B : Arm D r) (w : PermutationRank.Perm D)
    (isMax : FlagLongest.Maximal B.cuts A.cuts w)
    (ldim : ∀a,A.cut a=N.copies.countP (fun z=>z.1≤a))
    (rdim : ∀b,B.cut b=N.copies.countP (fun z=>flip r z.2≤b))
    (grid : ∀a b,PermutationRank.rank w (B.cut b) (A.cut a)=CDF (N.copies.map (changeRight r)) a b) :
    w=(orbit N size).w := by
  have l : A.cut=(orbit N size).left.cut := funext fun a=>(ldim a).trans (orbit_left_cut N size a).symm
  have t : B.cut=(orbit N size).right.cut := funext fun b=>(rdim b).trans (orbit_right_cut N size b).symm
  apply FlagOrbitConstruction.unique N size
  · simpa only [Arm.cuts,l,t] using isMax
  · simpa only [l,t] using grid
end MuThree.Application.FlagFrameCoordinates
