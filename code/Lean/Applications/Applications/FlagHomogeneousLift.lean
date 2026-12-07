import Applications.FlagEveryCut
import Applications.FlagWebLattice
import Applications.FlagIntegralAssembly

/-! The two coefficient changes of the same integral web and the actual
finite biproduct splittings suffice to find the unshifted residue
summand. The index and split-comparison data in a multiplicity row are
outputs of the calculation. -/
noncomputable section
namespace MuThree.Application.FlagHomogeneousLift
open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents FlagEveryCut FlagMissingMatching
open FlagMatchingScalars FlagMultiplicity FlagSelectedLift FlagPhysicalFamily FlagPhysicalCut FlagWeightTheory FlagKwon FlagOriginal
open MuThree.BinaryGeometry.Pairing MuThree.MixedHom MuThree.FlagLabels FlagTableSize FlagRoute FlagOrderMultiplicity
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts preservesBinaryBiproducts_of_preservesBinaryProducts
noncomputable local instance decLabel {r ν} : DecidableEq (Label r ν) := Classical.decEq _
variable {C : Type} [Category.{0} C] [Preadditive C] [HasFiniteBiproducts C]

private def splitSucc {n : ℕ} (f : Fin (n+1) → C) :
    (⨁ f) ≅ f 0 ⊞ ⨁fun i : Fin n=>f i.succ where
  hom:=biprod.lift (biproduct.π f 0) (biproduct.lift fun i : Fin n=>biproduct.π f i.succ)
  inv:=biprod.desc (biproduct.ι f 0) (biproduct.desc fun i : Fin n=>biproduct.ι f i.succ)
  hom_inv_id:=by
    rw [biprod.lift_desc,biproduct.lift_desc]
    simpa only [Fin.sum_univ_succ] using (biproduct.total (f:=f))
  inv_hom_id:=by
    apply biprod.hom_ext
    · apply biprod.hom_ext'
      · simp
      · apply biproduct.hom_ext'
        intro i
        simp [Fin.succ_ne_zero]
    · apply biproduct.hom_ext
      intro j
      apply biprod.hom_ext'
      · simp [Ne.symm (Fin.succ_ne_zero _)]
      · apply biproduct.hom_ext'
        intro i
        by_cases h:i=j
        · subst j; simp
        · simp [h]

/-- Finite additivity for any normalized character on a preadditive
category comes from its binary biproduct and isomorphism laws. -/
theorem sum_character (f : C → ℕ) (same : ∀{A B : C},(A≅B) → f A=f B)
    (add : ∀A B,f (A⊞B)=f A+f B) (n : ℕ) (X : Fin n → C) :
    f (⨁ X)=∑i,f (X i) := by
  induction n with
  | zero =>
    have z : IsZero (⨁ X) := (IsZero.iff_id_eq_zero _).mpr (by simpa using (biproduct.total (f:=X)).symm)
    have e:=same (isoBiprodZero (X:=⨁ X) z)
    rw [add] at e
    simp only [Finset.univ_eq_empty,Finset.sum_empty]
    omega
  | succ n ih =>
    rw [same (splitSucc X),add,ih,Fin.sum_univ_succ]

theorem split_character {E I : Type} [Category.{0} E] [Preadditive E] [HasFiniteBiproducts E]
    (F : C ⥤ E) [F.Additive] (f : E → ℕ) (same : ∀{A B : E},(A≅B) → f A=f B)
    (add : ∀A B,f (A⊞B)=f A+f B) {W : C} (D : Split I W) :
    f (F.obj W)=∑i,f (F.obj (D.object i)) := by
  rw [same (F.mapIso (decomposition D) ≪≫ F.mapBiproduct _)]
  exact sum_character f same add _ _

/-- In degree zero there is a single occupied summand. Its copy at the
opposite degree from self-duality would occur at twice its shift,
forcing that shift to vanish. All other coefficients of that row vanish
by the same direct-sum upper bound. -/
theorem select {I : Type} [DecidableEq I] (P : Decomposition I) (x : I) {n : ℕ}
    (label : Fin n → I) (shift : Fin n → ℤ) (absent : ∀a,label a≠x)
    (whole : ∀d,(∑a,P.coeff (label a) x (d-shift a))=one d) :
    ∃a,label a≠x ∧ shift a=0 ∧ P.coeff (label a) x=one := by
  classical
  have unit:=whole 0
  rw [one,Finsupp.single_eq_same] at unit
  obtain ⟨b,hit⟩ : ∃b,P.coeff (label b) x (0-shift b)≠0 := by
    by_contra! h
    rw [Finset.sum_eq_zero (fun i _=>h i)] at unit
    omega
  have bound (t : ℤ) : P.coeff (label b) x t≤one (t+shift b) := by
    have z:=Finset.single_le_sum (f:=fun a=>P.coeff (label a) x (t+shift b-shift a))
      (fun _ _=>Nat.zero_le _) (Finset.mem_univ b)
    simpa only [whole,add_sub_cancel_right] using z
  have hitPositive : 0<P.coeff (label b) x (shift b) := by
    rw [zero_sub,P.selfdual] at hit
    omega
  have s0 : shift b=0 := by
    by_contra bad
    have h:=bound (shift b)
    rw [one,Finsupp.single_eq_of_ne (by omega : (0:ℤ)≠shift b+shift b)] at h
    omega
  refine ⟨b,absent b,s0,?_⟩
  ext d
  have h:=bound d
  rw [s0,add_zero] at h
  by_cases hd:d=0
  · subst d
    rw [one,Finsupp.single_eq_same] at h ⊢
    rw [s0] at hitPositive
    omega
  · rw [one,Finsupp.single_eq_of_ne (Ne.symm hd)] at h ⊢
    omega


/-- An integral object realized in the two coefficient systems. Its
reduction and extension are object isomorphisms of actual projectives. -/
structure Lifted {bs : List Bool} {Q : Crystal bs} {A : Type} [Category.{0} A] [Preadditive A]
    [HasFiniteBiproducts A] {P : Brauer (Label bs.length (weights bs)) A}
    (U : FlagWebLattice.System Q P) (X : Karoubi Q.C) (Y : Karoubi A) where
  object : U.O
  residue : U.reduce.obj object ≅ Y
  generic : U.generic.obj object ≅ U.extend.obj X

private theorem selected_flags {S : SchubertTheory} (L : Literature S) {bs : List Bool} {p : ℕ} [Fact p.Prime]
    (T : Weight S bs.length (weights bs) p L.native) (x w : Label bs.length (weights bs))
    (ne : w≠x) (entry : T.cyclotomic.coefficients.coeff w x=one)
    (flow : x.val.cols=signedColumns bs.length (signAt bs)) :
    let D:=flagSize bs.length (weights bs)
    let v:=(FlagOrbitConstruction.orbit (L.native w) (from_content _ _ _ (total_weights bs).1 w.property)).w
    PermutationRank.Strict (Layered.triples D) v ∧ LongestDecreasingBound (FlagLongest.word v) 3 ∧ S.KL D p (Layered.triples D) v=one := by
  let O:=orbitChart L.RS T (total_weights bs).1
  have lo := matching_permutation L.RS _ (O.native x) (signAt bs) (cutDimension_eq_dimension bs).symm flow
  have hne : (O.native x).w≠(O.native w).w :=
    fun eqn=>ne (O.dynkin.injective (FlagRoute.injective (O.survives x) (O.survives w) eqn)).symm
  have oneAt (d) := (FlagArbitraryCut.coefficient O _ _ (T.reciprocity x) w x d).symm.trans
      (DFunLike.congr_fun entry d)
  have occurs : 0<FlagTransfer.coeff O.atlas.full.stage.chars (O.native w).w (O.native x).w 0 := by
    rw [oneAt];change 0<(Finsupp.single 0 1 : Laurent) 0;rw [Finsupp.single_eq_same];decide
  have ordered:=FlagRoute.strict O.atlas.full.stage T.support _ _ hne occurs
  refine ⟨lo ▸ ordered,(arrays _ (O.native w) L.RS).2,?_⟩
  ext d
  rw [←lo,T.character]
  exact oneAt d

/-- The matching occurs exactly once in the entire rational character,
in its unshifted degree. This derivation uses both integral generators
and the actual maps of every summand of W. -/
theorem whole_generic {bs : List Bool} (X : Crystal bs) {G : IntegralPair} {Q : MixedGroups} {V : X.C}
    (ord : SplitModel (I:=Label bs.length (weights bs)) ℚ Q G V (X.object none))
    (basis : ∀i s b d,X.char.char ((toKaroubi _).obj (ord.models.obj i s)) b d=atom i b (d-s))
    {n i j} (full : FullAt G i j n) (pos : 0<n) (nz : 𝟙 (X.object none)≠0)
    (scalars : ∀f : End (X.object none),∃a : ℚ,f=a • 𝟙 (X.object none))
    (labels : FlagMissingMatching.Labels ord.decomposition (X.object none) (X.name none)) (d : ℤ) :
    X.char.char ((toKaroubi _).obj V) (X.name none) d=one d := by
  let x:=X.name none
  let A:=ord.decomposition
  obtain ⟨a,ha,only⟩:=generic_unique ord.maps full pos nz scalars A x labels
  have shifted:=no_shift A x labels a ha
  let f (Y : Karoubi X.C):=X.char.char Y x d
  have iso {U V : Karoubi X.C} (h:U≅V) : f U=f V:=congrFun (congrFun (X.char.invariant _ _ ⟨h⟩) x) d
  have atLabel (t : Fin A.N) :
      f ((toKaroubi _).obj (A.object t))=atom (A.label t) x (d-A.shift t) :=
    (iso ((toKaroubi _).mapIso (ord.named t))).trans (basis _ _ _ _)
  have sum:=split_character (toKaroubi _) f iso (fun _ _=>X.char.add ..) A
  change f ((toKaroubi _).obj V)=one d
  rw [sum,Finset.sum_eq_single a,atLabel,ha,shifted,sub_zero,atom,one,Finsupp.single_apply]
  · simp [eq_comm (a:=d)]
  · intro z _ diff
    rw [atLabel];exact if_neg (fun h=>diff (only z h.1))
  · simp

/-- Proposition 4D.1 from simultaneous coefficient change of the
integral matching and web. There is no chosen residue summand,
multiplicity bijection, equality of the two web characters, or
identification of the residue matching among these inputs. -/
theorem arbitrary {S : SchubertTheory} (L : Literature S) {bs : List Bool} (X : Crystal bs)
    {G : IntegralPair} (Q : MixedGroups) {V : X.C} (ord : SplitModel (I:=Label bs.length (weights bs)) ℚ Q G V (X.object none))
    (B₀ : CircleLaw) (zeroFoams : FlagMatchingScalars.Fiber B₀ (adjacentArcs bs.length) ℚ (X.object none))
    (ordinaryBasis : ∀i s b d,X.char.char ((toKaroubi _).obj (ord.models.obj i s)) b d=atom i b (d-s))
    {n p : ℕ} (pos : 0<n) (hp : p.Prime) (dvd : p∣n) {inc pr} (full : FullAt G inc pr n)
    [Fact p.Prime] {E : Type} [Category.{0} E] [Preadditive E] [HasFiniteBiproducts E] [Linear (ZMod p) E]
    {W M : E} (res : SplitModel (I:=Label bs.length (weights bs)) (ZMod p) Q G W M)
    (Bₚ : CircleLaw) (modFoams : FlagMatchingScalars.Fiber Bₚ (adjacentArcs bs.length) (ZMod p) M)
    (words : FlagSignedPresentation.Words (X.name none).val E (L.allWeights _ _ (signed_content bs) p hp).A (ZMod p))
    (projective : let T:=L.allWeights _ _ (signed_content bs) p hp;let B:=FlagSignedPresentation.equivalence words;
      ∀a s,B.functor.obj ((toKaroubi _).obj (res.models.obj a s))≅(T.cyclotomic.shifts s).obj (T.cyclotomic.projective a))
    (U : FlagWebLattice.System X (L.allWeights _ _ (signed_content bs) p hp).cyclotomic)
    (matchLift : Lifted U ((toKaroubi _).obj (X.object none)) ((FlagSignedPresentation.equivalence words).functor.obj ((toKaroubi _).obj M)))
    (webLift : Lifted U ((toKaroubi _).obj V) ((FlagSignedPresentation.equivalence words).functor.obj ((toKaroubi _).obj W))) :
    let D:=flagSize bs.length (weights bs)
    let x:=Layered.triples D
    ∃a : Fin res.decomposition.N,let u:=res.decomposition.label a;
      let w:=(FlagOrbitConstruction.orbit (L.native u) (from_content _ _ _ (total_weights bs).1 u.property)).w
      u≠X.name none ∧ res.decomposition.shift a=0 ∧
      (L.allWeights _ _ (signed_content bs) p hp).cyclotomic.coefficients.coeff u (X.name none)=one ∧
      PermutationRank.Strict x w ∧ LongestDecreasingBound (FlagLongest.word w) 3 ∧ S.KL D p x w=one := by
  let T:=L.allWeights _ _ (signed_content bs) p hp
  let B:=FlagSignedPresentation.equivalence words
  let functor:=(toKaroubi E) ⋙ B.functor
  letI : B.functor.Additive:= B.functor.additive_of_preserves_binary_products
  let x:=X.name none
  obtain ⟨nz,ind,schur⟩:=summands_scalar zeroFoams
  obtain ⟨nzp,indp,_⟩:=summands_scalar modFoams
  obtain ⟨i,s,⟨e⟩⟩:=ord.classify _ ind
  let qiso:=(toKaroubi _).mapIso e
  have eq (b d) : X.char.char ((toKaroubi _).obj (X.object none)) b d=atom i b (d-s) := by
    rw [X.char.invariant _ _ ⟨qiso⟩,ordinaryBasis]
  have appears:=X.own none
  rw [eq] at appears
  have key : i=x ∧ s=0:=by
    by_cases h:i=X.name none <;> by_cases z:s=0 <;> simp_all [atom,x]
  obtain ⟨rfl,rfl⟩:=key
  obtain ⟨b,t,⟨g⟩⟩:=res.classify _ indp
  have stableR:=FlagWebLattice.object U matchLift.object _ _ matchLift.residue matchLift.generic
  have stableW:=FlagWebLattice.object U webLift.object _ _ webLift.residue webLift.generic
  have rules (a s d b) : T.cyclotomic.char (functor.obj (res.models.obj a s)) b d=T.cyclotomic.coefficients.coeff a b (d-s) := by
    exact (congrFun (congrFun (T.cyclotomic.invariant _ _ ⟨projective a s⟩) b) d).trans (T.cyclotomic.graded ..)
  have row (a d) : T.cyclotomic.coefficients.coeff b a (d-t)=atom (X.name none) a d := by
    exact (rules b t d a).symm.trans ((congrFun (congrFun (T.cyclotomic.invariant _ _ ⟨functor.mapIso g⟩).symm a) d).trans
      ((congrFun (congrFun stableR a) d).trans (by simpa [x] using eq a d)))
  have diag:=row b t
  rw [sub_self,T.cyclotomic.coefficients.diagonal] at diag
  have key : b=X.name none ∧ t=0:=by
    by_contra bad
    have nok : ¬(X.name none=b ∧ t=0):=fun e=>bad ⟨e.1.symm,e.2⟩
    simp only [atom,if_neg nok] at diag
    omega
  obtain ⟨rfl,rfl⟩:=key
  have lab:=normalizedLabels res _ g
  have absent:=residue_absent p res.maps full dvd nzp res.decomposition (X.name none) lab
  have fullW:=whole_generic X ord ordinaryBasis full pos nz schur (normalizedLabels ord _ e)
  have whole (d) : (∑a,T.cyclotomic.coefficients.coeff (res.decomposition.label a) x (d-res.decomposition.shift a))=one d := by
    let f (Y : Karoubi T.A):=T.cyclotomic.char Y x d
    have iso {U V : Karoubi T.A} (h:U≅V) : f U=f V:=congrFun (congrFun (T.cyclotomic.invariant _ _ ⟨h⟩) x) d
    have sum:=split_character functor f iso (fun _ _=>T.cyclotomic.add ..) res.decomposition
    have right (a : Fin res.decomposition.N) : f (functor.obj (res.decomposition.object a))=
        T.cyclotomic.coefficients.coeff (res.decomposition.label a) x (d-res.decomposition.shift a) :=
      (iso (functor.mapIso (res.named a))).trans (rules ..)
    simp only [right] at sum
    exact sum.symm.trans ((congrFun (congrFun stableW x) d).trans (fullW d))
  obtain ⟨a,ne,z,entry⟩:=select T.cyclotomic.coefficients x res.decomposition.label res.decomposition.shift absent whole
  obtain ⟨lt,avoids,kl⟩:=selected_flags L T x _ ne entry X.matching_table
  exact ⟨a,ne,z,entry,lt,avoids,kl⟩

end MuThree.Application.FlagHomogeneousLift

