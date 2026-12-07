import Applications.HoneycombExpansion

/-! The global semisimple block in Theorem 1E.1 is indexed by all actual
colorings with this outer boundary. A foam supported in a single disk
cannot change a color on a physical edge outside that disk. This local
support property implies vanishing of the off-block matrix entries used
in the packed trace calculation. -/
noncomputable section
namespace MuThree.Application.HoneycombExpansion
open Honeycomb Honeycomb.Patches Multiplicity DeformedFlower SmallWebs
open Polynomial CategoryTheory

private def tri (x : Honeycomb.Disk.Vertex) : Tri := ⟨x.down,x.u,x.v⟩
private def wholeCode (L : ℕ) (f : Global L) (v : Application.Disk.Site L) (d : Fin 3) : Color :=
  f.val (slot (tri v.val) d)

instance (L : ℕ) : Fintype (Global L) := by
  classical
  apply Fintype.ofInjective (wholeCode L)
  intro f g eqn
  apply Subtype.ext
  funext e
  by_cases hit : used L e
  · obtain ⟨t,d,ht,rfl⟩ := hit
    exact congrFun (congrFun eqn ⟨triVertex t,ht⟩) d
  · rw [f.property.2 _ (Or.inl hit),g.property.2 _ (Or.inl hit)]

private theorem fork_faithful (L : ℕ) {f g : GlobalFork L} (h : f.val.1=g.val.1) : f=g := by
  apply Subtype.ext
  apply Prod.ext h
  exact funext (fun i => (f.property i).1.trans (g.property i).1.symm)
instance (L : ℕ) : Fintype (GlobalFork L) := Fintype.ofInjective (fun f : GlobalFork L => f.val.1) (fun _ _ h => fork_faithful L h)

def Whole (L : ℕ) (forked : Bool) := if forked then GlobalFork L else Global L
instance (L : ℕ) (forked : Bool) : Fintype (Whole L forked) := by
  cases forked <;> unfold Whole <;> simp only [Bool.false_eq_true,if_false,if_true] <;> infer_instance
instance (L : ℕ) (forked : Bool) : DecidableEq (Whole L forked) := Classical.decEq _

def edgeValue (L : ℕ) (b : Bool) : Whole L b → Edge → Color := by
  cases b
  · exact fun f => f.val
  · exact fun f => f.val.1.val
def includeFixed (L : ℕ) (b : Bool) : space L b ↪ Whole L b := by
  cases b
  · exact ⟨globalize L,fun _ _ h=>Subtype.ext (congrArg (fun w : Global L => w.val) h)⟩
  · refine ⟨globalizeFork L,fun a z h=>Subtype.ext ?_⟩
    apply Prod.ext
    · exact Subtype.ext (congrArg (fun t : GlobalFork L=>t.val.1.val) h)
    · exact congrArg (fun t : GlobalFork L=>t.val.2) h

def embedded (L : ℕ) (b : Bool) : Packing.States (Finset.univ : Finset (Hex L)) ↪ Whole L b :=
  (geometry L b).symm.toEmbedding.trans (includeFixed L b)

private theorem periodic_fixed (L : ℕ) (b : Bool) (i : Packing.States (Finset.univ : Finset (Hex L)))
    (e : Edge) (outside : ¬Inside (Hex L) e) : edgeValue L b (embedded L b i) e=periodic e := by
  cases b
  · exact ((physicalFiber L).symm i).property.2 _ outside
  · exact ((physicalFiber L).symm i).property.2 _ outside

private theorem exact_block (L : ℕ) (b : Bool) (k : Whole L b)
    (ok : ∀ e, ¬Inside (Hex L) e → edgeValue L b k e=periodic e) : k∈Set.range (embedded L b) := by
  cases b with
  | false =>
    let f : Fiber (Hex L) L := ⟨k.val,k.property.1,ok⟩
    refine ⟨geometry L false f,?_⟩
    change includeFixed L false ((geometry L false).symm (geometry L false f))=k
    rw [Equiv.symm_apply_apply];rfl
  | true =>
    let f : Fiber (Hex L) L := ⟨k.val.1.val,k.val.1.property.1,ok⟩
    refine ⟨geometry L true (fork L f),?_⟩
    change includeFixed L true ((geometry L true).symm (geometry L true (fork L f)))=k
    rw [Equiv.symm_apply_apply]
    apply fork_faithful; rfl

variable {K A B R Label C : Type} [Field K] [CharZero K] [Ring A] [Algebra K A]
variable [Algebra K[X] A] [Fintype B] [Ring R] [DecidableEq Label] [Category C] [Preadditive C]

/-- The generator and single-disk evaluation laws on the actual colors.
The vanishing law applies to an individual unchanged physical edge. -/
structure LocalEvaluation (L : ℕ) (b : Bool) (F : FoamInterpretation) (H : Composition K F)
    (G : Exterior (I:=Hex L) F H) (A : Type) [Ring A] [Algebra K A] where
  endos : A →ₐ[K] Matrix (Whole L b) (Whole L b) K
  insert (a : Hex L) : ArcEnds K →ₗ[K] A
  stacking (a : Hex L) : insert a unitArc*insert a unitArc=insert a (H.stack (F.p SmallWebs.flower) (F.i SmallWebs.flower))
  disjoint (a z : Hex L) (h : a≠z) : Commute (insert a unitArc) (insert z unitArc)
  vertical (a : Hex L) (x y : Whole L b) (e : Edge) (untouched : ∀s, placed a s≠e)
    (different : edgeValue L b x e≠edgeValue L b y e) : endos (insert a unitArc) x y=0
  localMatrix (a : Hex L) (x y : Packing.States (Finset.univ : Finset (Hex L))) :
    endos (insert a unitArc) (embedded L b x) (embedded L b y)=(G.cup Finset.univ a*G.cap Finset.univ a) x y

def toGluing {L : ℕ} {b : Bool} {F : FoamInterpretation} {H : Composition K F}
    {G : Exterior (I:=Hex L) F H} (T : LocalEvaluation L b F H G A) : Gluing F H G Finset.univ A where
  sandwich := T.insert
  stack a _ := T.stacking a
  apart a z _ _ h := T.disjoint a z h
  full := ⟨Whole L b,embedded L b,T.endos⟩
  vertical a _ i k outside := by
    by_contra h
    apply outside
    apply exact_block
    intro e untouched
    by_contra ne
    apply h
    apply T.vertical a _ _ e (fun s eqn=>untouched ⟨(a,s),eqn⟩)
    rw [periodic_fixed _ _ _ _ untouched]
    exact fun h => ne h.symm
  entry a _ := by ext x y; exact T.localMatrix a x y

theorem honeycomb {L : ℕ} (b : Bool) (F : FoamInterpretation) (H : Composition K F)
    (G : Exterior (I:=Hex L) F H) (T : LocalEvaluation L b F H G A) (basis : _root_.Basis B K[X] A)
    (reduce : A →+* R) (fiber : ∀z, reduce z=0 → ∀i,(basis.repr z i).coeff 0=0)
    (D : GradedWeb R Label C (vertices L b) (boundary L b)) (large : 8192*(65+1)≤L) :
    ∃qs : List R, (∀q∈qs, IsIdempotentElem q ∧ q≠0) ∧ qs.Nodup ∧ qs.Pairwise orth ∧ qs.sum=1 ∧
      2^(L^2/512)≤qs.length ∧ ∃l s,2^(L^2/512)≤D.coefficient l s := by
  obtain ⟨_,qs,each,pw,sum,many,high⟩ := disk_coefficients L b F H G (toGluing T) basis reduce fiber D large
  have margin := packing_margin L 65 large
  have nodup : qs.Nodup := pw.imp_of_mem (by
    intro a z ha _ diff eqn
    have hh := each a ha
    refine hh.2 (hh.1.eq.symm.trans ?_)
    simpa [←eqn] using diff.1)
  exact ⟨qs,each,nodup,pw,sum,le_trans (Nat.pow_le_pow_right (by decide) (by omega)) many,high⟩
end MuThree.Application.HoneycombExpansion
