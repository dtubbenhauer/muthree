import Applications.PackingMultiplicity
import Applications.PackingFamily
import MuThree.HoneycombFork

/-! Theorem 1E.1 on the physical disk and the disk with its negative legs
forked. The category inputs below are the general decomposition, grading,
closed Hom rank and canonical coefficient rules for a self-dually
normalized web projective. No multiplicity or shift bound is an input. -/
noncomputable section
namespace MuThree.Application.HoneycombExpansion
open CategoryTheory Honeycomb Honeycomb.Patches Multiplicity DeformedFlower SmallWebs
open scoped Polynomial
open Polynomial

def squareInHex {L r : ℕ} (hl : 8*r+2≤L) (p : Grid r) : Hex L :=
  ⟨(p.1.val,p.2.val),by
    have hi := p.1.isLt
    have hj := p.2.isLt
    constructor
    · omega
    · unfold inDisk; omega⟩

theorem square_card {r L : ℕ} (hl : 8*r+2≤L) : (r+1)^2≤Fintype.card (Hex L) := by
  have inj : Function.Injective (squareInHex hl) := by
    intro a b h
    have coords := congrArg Subtype.val h
    have x : (a.1.val : ℤ)=b.1.val := congrArg Prod.fst coords
    have y : (a.2.val : ℤ)=b.2.val := congrArg Prod.snd coords
    apply Prod.ext <;> apply Fin.ext <;> omega
  simpa [Grid,pow_two] using Fintype.card_le_of_injective _ inj

def vertices (L : ℕ) (forked : Bool) := if forked then Fintype.card (Application.Disk.ForkedSites L) else
  Fintype.card (Application.Disk.DoubleSites L)
def boundary (L : ℕ) (forked : Bool) := (if forked then 9 else 6)*(L+1)

def space (L : ℕ) (forked : Bool) := if forked then ForkFiber L else Fiber (Hex L) L

def geometry (L : ℕ) (forked : Bool) : space L forked ≃ Packing.States (Finset.univ : Finset (Hex L)) := by
  cases forked with
  | false => exact physicalFiber L
  | true => exact Equiv.trans ⟨forgetFork,fork L,fork_forget L,fun _=>rfl⟩ (physicalFiber L)

variable {R Label C : Type} [Ring R] [DecidableEq Label] [Category C] [Preadditive C]

/-- In a graded Krull–Schmidt category an occurrence of a shifted object
gives mutually retracting homogeneous maps of opposite degrees. Closed
diagram evaluation computes the graded Hom rank. The last two fields are
the boundary-state indexing and graded coefficient law of MPT14, Thm. 5.31. -/
structure GradedWeb (R Label C : Type) [Ring R] [DecidableEq Label] [Category C] [Preadditive C]
    (v b : ℕ) extends Decomposition R Label where
  web : C
  label : Label → C
  nonzero (l : Label) : 𝟙 (label l)≠0
  grade : ∀ {A B : C},(A ⟶ B) → ℤ → Prop
  zeroEnd : Subring (CategoryTheory.End web)
  degreeZero (f : CategoryTheory.End web) : f∈zeroEnd ↔ grade f 0
  algebra : R ≃+* zeroEnd
  product {A B D:C} (f : A ⟶ B) (g : B ⟶ D) (i j : ℤ) : grade f i → grade g j → grade (f ≫ g) (i+j)
  selfDual (p : Label×ℤ) : p∈factors 1 → (p.1,-p.2)∈factors 1
  occurrence (l : Label) (s : ℤ) : (l,s)∈factors 1 →
    ∃c : Copy (label l) web, grade c.inc s ∧ grade c.proj (-s)
  closedHom (f : web ⟶ web) (d : ℤ) : f≠0 → grade f d →
    ∃j : ℤ, SpiderDegrees.Term v 0 j ∧ d≤j+b
  state : Label → Fin b → Fin 3
  uniqueState : Function.Injective state
  coefficient : Label → ℤ → ℕ
  coordinate (l : Label) (s : ℤ) : coefficient l s=(factors 1).count (l,s)

theorem shift_limit (L : ℕ) (forked : Bool) (D : GradedWeb R Label C (vertices L forked) (boundary L forked))
    (p : Label×ℤ) (h : p∈D.factors 1) : p.2.natAbs≤32*(L+1)^2 := by
  have dy := D.selfDual _ h
  let a : ℤ := p.2.natAbs
  have both : (p.1,a)∈D.factors 1 ∧ (p.1,-a)∈D.factors 1 := by
    have s : a=p.2 ∨ a= -p.2 := by dsimp [a]; omega
    rcases s with s|s <;> simp [s,h,dy]
  obtain ⟨lo,_,low⟩ := D.occurrence _ _ both.2
  obtain ⟨hi,high,_⟩ := D.occurrence _ _ both.1
  obtain ⟨f,nz,gr⟩ := degree_between lo hi (D.nonzero _) a (@D.grade) (@D.product) (by simpa using low) high
  obtain ⟨j,term,cal⟩ := D.closedHom _ _ nz gr
  have v : vertices L forked≤4*(2*L+2)^2+6*(L+1) := by
    cases forked <;> first | exact Application.Disk.forked_count L | exact Application.Disk.double_count L
  have b : boundary L forked≤9*(L+1) := by cases forked <;> simp [boundary]
  exact SpiderDegrees.disk_shift_bound _ _ _ _ _ term v b cal

theorem disk_coefficients {K A B : Type} [Field K] [CharZero K] [Ring A] [Algebra K A] [Algebra K[X] A]
    [Fintype B] (L : ℕ) (forked : Bool) (F : FoamInterpretation) (H : Composition K F)
    (G : Exterior (I:=Hex L) F H) (S : Gluing F H G Finset.univ A) (basis : _root_.Basis B K[X] A)
    (reduce : A →+* R) (fiber : ∀z, reduce z=0 → ∀i,(basis.repr z i).coeff 0=0)
    (D : GradedWeb R Label C (vertices L forked) (boundary L forked)) (large : 8192*(65+1)≤L) :
    Nonempty (space L forked ≃ Packing.States (Finset.univ : Finset (Hex L))) ∧
    ∃qs : List R, (∀q∈qs, IsIdempotentElem q ∧ q≠0) ∧ qs.Pairwise orth ∧ qs.sum=1 ∧
      2^squarePacking L≤qs.length ∧ ∃l s,2^(L^2/512)≤D.coefficient l s := by
  classical
  let Q := fun f : Hex L → Bool => reduce (packed S (mask L f))
  obtain ⟨each,apart,total⟩ := ordinary_family L F H G S basis reduce fiber
  let allMasks := (Finset.univ : Finset (Hex L → Bool)).toList
  let qs := allMasks.map Q
  have eachQ (q : R) (hq : q∈qs) : IsIdempotentElem q ∧ q≠0 := by
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hq
    exact each f
  have pairs : qs.Pairwise orth := List.pairwise_map.mpr (Finset.univ.nodup_toList.imp
    (fun {f g} h => ⟨apart h,apart h.symm⟩))
  have whole : qs.sum=1 := by simpa [qs,allMasks,Q,Finset.sum_map_toList] using total
  have square := square_card (r:=(L-2)/8) (L:=L) (by omega)
  have many : 2^squarePacking L≤qs.length := by
    have num := Nat.pow_le_pow_right (by decide : 0<2) square
    simpa [qs,allMasks,squarePacking] using num
  have b : boundary L forked≤9*(L+1) := by cases forked <;> simp [boundary]
  obtain ⟨p,_,high⟩ := large_coefficient D.toDecomposition L _ large b D.state D.uniqueState (shift_limit L forked D) qs eachQ pairs whole many
  exact ⟨⟨geometry L forked⟩,qs,eachQ,pairs,whole,many,p.1,p.2,by rw [D.coordinate]; exact high⟩

end MuThree.Application.HoneycombExpansion
