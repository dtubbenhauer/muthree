import MuThree.Abacus
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! §4H, manuscript lines 1995–2020. Permutations act on columns on the
left. The residue list therefore uses the inverse permutation. All Hecke
coordinates in this file have already been specialized at v=1. -/
noncomputable section
namespace MuThree.Application.James
open MuThree.Flags
open scoped BigOperators

abbrev Perm (D : ℕ) := Equiv.Perm (Fin D)

structure Coordinates (D : ℕ) where
  /-- Ordinary KL columns in the standard basis. -/
  ordinary : Perm D → Perm D → ℕ
  /-- p-canonical columns in the ordinary KL basis. -/
  change : ℕ → Perm D → Perm D → ℕ
  unitOrdinary (t) : ordinary t t = 1
  unitChange (p t) : change p t t = 1

def Coordinates.modular {D} (H : Coordinates D) (p : ℕ) (x w : Perm D) : ℕ :=
  ∑ t : Perm D, H.change p t w * H.ordinary x t

/-- The w term is the entire ordinary coordinate. The separate x term gives
at least one more, even when other p-canonical summands intervene. -/
theorem strict_standard {D} (H : Coordinates D) {p} {x w : Perm D}
    (ne : x ≠ w) (extra : 0 < H.change p x w) :
    H.ordinary x w < H.modular p x w := by
  classical
  let f := fun t => H.change p t w * H.ordinary x t
  have bound : ∑ t ∈ ({x,w} : Finset (Perm D)), f t ≤ ∑ t : Perm D, f t :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have h : H.change p x w + H.ordinary x w ≤ ∑ t : Perm D, f t := by
    simpa [f,Finset.sum_pair ne,H.unitChange,H.unitOrdinary] using bound
  change H.ordinary x w < ∑ t : Perm D, f t
  omega

def residues {D} (t : Perm D) := (List.finRange D).map (fun i => (t.symm i).val)

theorem residues_perm {D} (t : Perm D) : (residues t).Perm (List.range D) := by
  rw [List.perm_ext_iff_of_nodup]
  · intro x
    simp only [residues,List.mem_map,List.mem_range]
    constructor
    · rintro ⟨i,_,rfl⟩; exact (t.symm i).isLt
    · intro hx; exact ⟨t ⟨x,hx⟩,List.mem_ofFn.mpr ⟨_,rfl⟩,by simp⟩
  · apply List.Nodup.map
    · intro i j h; exact t.symm.injective (Fin.ext h)
    · exact List.nodup_finRange _
  · exact List.nodup_range

def rows {D} (p : ℕ) (t : Perm D) := Abacus.shiftedRows p (residues t)

def partition {D p : ℕ} (positive : 0<p) (size : D≤p) (t : Perm D) : YoungDiagram :=
  (YoungDiagram.ofRowLens (rows p t)
    (Abacus.empty_core_and_weight p D positive size (residues t) (residues_perm t)).1).transpose

private theorem rows_length (p : ℕ) {D} (t : Perm D) : (rows p t).length=D := by
  have lengths (xs : List ℕ) : (Abacus.shiftedRows p xs).length=xs.length := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => simp [Abacus.shiftedRows,ih]
  exact (lengths _).trans (by simp [residues])

/-- All adjacent row-length differences in the *conjugate* are strictly less
than p. In particular its simple survives the Schur functor. -/
theorem partition_restricted {p D} (size : D<p) (t : Perm D) (j : ℕ) :
    let η := partition (Nat.lt_of_le_of_lt (Nat.zero_le D) size) size.le t
    η.rowLen j - η.rowLen (j+1) < p := by
  dsimp only
  have height : (partition (by omega) size.le t).rowLen j ≤ D := by
    by_contra! larger
    have h := (YoungDiagram.mem_iff_lt_rowLen).mpr larger
    rw [partition,YoungDiagram.mem_transpose,YoungDiagram.mem_ofRowLens] at h
    obtain ⟨bad,_⟩ := h
    change D < (rows p t).length at bad
    rw [rows_length] at bad
    omega
  omega

/-- Every beta-number is obtained from the actual untransposed row by adding
the length of its tail. This fixes the choice of transpose and abacus display. -/
def display : List ℕ → List ℕ
  | [] => []
  | a::as => (a+as.length)::display as

private theorem display_shift (p : ℕ) (hp : 0<p) (xs : List ℕ) :
    display (Abacus.shiftedRows p xs) = Abacus.betaNumbers p xs := by
  have length (ys : List ℕ) : (Abacus.shiftedRows p ys).length=ys.length := by
    induction ys with
    | nil => rfl
    | cons _ _ ih => simp [Abacus.shiftedRows,ih]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [Abacus.shiftedRows,display,Abacus.betaNumbers,List.cons.injEq,ih,and_true,length]
    have eq : (p-1+1)*xs.length=p*xs.length := by congr 1; omega
    rw [Nat.add_mul,Nat.one_mul] at eq
    omega

private theorem shape_card (rs : List ℕ) : (YoungDiagram.cellsOfRowLens rs).card=rs.sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [YoungDiagram.cellsOfRowLens,Finset.card_union_of_disjoint]
    · simp [ih]
    · apply Finset.disjoint_left.mpr
      rintro ⟨i,j⟩ left right
      have hi : i=0 := by simpa using (Finset.mem_product.mp left).1
      rcases Finset.mem_map.mp right with ⟨⟨k,l⟩,_,eqn⟩
      have e := congrArg Prod.fst eqn
      change k+1=i at e
      omega

theorem partition_card {D p : ℕ} (pos : 0<p) (bound : D≤p) (t : Perm D) :
    (partition pos bound t).card=p*triangle D := by
  change ((Equiv.prodComm ℕ ℕ).finsetCongr (YoungDiagram.cellsOfRowLens (rows p t))).card=_
  rw [Equiv.finsetCongr_apply,Finset.card_map,shape_card]
  exact (Abacus.empty_core_and_weight p D pos bound _ (residues_perm t)).2.1

/-- An empty-core abacus on distinct runners, recording the number of
single bead slides. The display may have trailing zero rows. The principal
block is unchanged by transposing the partition. -/
def Principal (p weight : ℕ) (η : YoungDiagram) : Prop :=
  ∃ (rs : List ℕ) (sorted : rs.Sorted (· ≥ ·)),
    η.transpose=YoungDiagram.ofRowLens rs sorted ∧
    ((display rs).map (· % p)).Perm (List.range rs.length) ∧
    ((display rs).map (· / p)).sum=weight

theorem principal_partition {D p : ℕ} (pos : 0<p) (bound : D≤p) (t : Perm D) :
    Principal p (triangle D) (partition pos bound t) ∧
    (rows p t).sum=p*triangle D := by
  have h := Abacus.empty_core_and_weight p D pos bound (residues t) (residues_perm t)
  refine ⟨⟨rows p t,h.1,by simp [partition],?_,?_⟩,h.2.1⟩
  · rw [rows_length]; simpa [rows, display_shift p pos] using h.2.2.1
  · simpa [rows, display_shift p pos] using h.2.2.2

/-- The labels here are actual Young diagrams. The two multiplicities refer
to the Schur images of costandards and simples, in the p-restricted convention.
Williamson, §8, final two displays, gives these identities for all permutations
in the Steinberg block when p is prime and p>D. -/
structure SchurComparison (D : ℕ) (H : Coordinates D) where
  rootOfUnity : ℕ → ℕ → YoungDiagram → YoungDiagram → ℕ
  symmetricGroup : ℕ → ℕ → YoungDiagram → YoungDiagram → ℕ
  ordinary_entry {p} (prime : p.Prime) (bound : D<p) (x w : Perm D) :
    rootOfUnity p (p*triangle D) (partition prime.pos bound.le x) (partition prime.pos bound.le w)
      = H.ordinary x w
  modular_entry {p} (prime : p.Prime) (bound : D<p) (x w : Perm D) :
    symmetricGroup p (p*triangle D) (partition prime.pos bound.le x) (partition prime.pos bound.le w)
      = H.modular p x w

theorem james_counterexample {D p : ℕ} {H : Coordinates D} (S : SchurComparison D H)
    (prime : p.Prime) (rank : 3≤D) (small : triangle D<p)
    {x w : Perm D} (ne : x≠w) (extra : 0<H.change p x w) :
    ∃ η ξ : YoungDiagram, Principal p (triangle D) η ∧ Principal p (triangle D) ξ ∧
      (∀j, ξ.rowLen j-ξ.rowLen (j+1)<p) ∧
      S.rootOfUnity p (p*triangle D) η ξ < S.symmetricGroup p (p*triangle D) η ξ := by
  have d : D<p := by
    have h := Nat.mul_le_mul_left D (show 2≤D-1 by omega)
    unfold triangle at small
    omega
  refine ⟨partition prime.pos d.le x,partition prime.pos d.le w,
    (principal_partition prime.pos d.le x).1,(principal_partition prime.pos d.le w).1,
    partition_restricted d w,?_⟩
  rw [S.ordinary_entry prime d,S.modular_entry prime d]
  exact strict_standard H ne extra

/-- In fundamental-weight coordinates, the pairing of wt+ρ with a positive
coroot of type A is a consecutive sum. -/
def InRange {D : ℕ} (p : ℕ) (wt : Fin (D-1) → ℕ) : Prop :=
  (∀i, wt i<p) ∧ ∀ i j : Fin (D-1), i≤j → ¬p ∣ ∑ k ∈ Finset.Icc i j, (wt k+1)

/-- A simple rational SL_D character and its predicted Lusztig character are
indexed by fundamental-weight coordinates. The generic criterion is exactly
Williamson, Proposition 7.2: under the conjecture the specialized ordinary
and modular columns agree on the entire finite Weyl group. -/
structure CharacterComparison (D : ℕ) (H : Coordinates D) where
  simple : ℕ → (Fin (D-1) → ℕ) → (Fin (D-1) → ℤ) → ℕ
  predicted : ℕ → (Fin (D-1) → ℕ) → (Fin (D-1) → ℤ) → ℤ
  criterion {p} (prime : p.Prime) (size : D<p)
    (holds : ∀ wt, InRange p wt → ∀ χ, (simple p wt χ : ℤ)=predicted p wt χ) :
    ∀ x w : Perm D, H.modular p x w=H.ordinary x w

theorem lusztig_counterexample {D p : ℕ} {H : Coordinates D} (L : CharacterComparison D H)
    (prime : p.Prime) (size : D<p) {x w : Perm D} (ne : x≠w) (extra : 0<H.change p x w) :
    ∃ wt χ, InRange p wt ∧ (L.simple p wt χ : ℤ)≠L.predicted p wt χ := by
  classical
  by_contra! all_eq
  have yes := L.criterion prime size (fun wt h χ => all_eq wt χ h) x w
  exact (strict_standard H ne extra).ne yes.symm

/-- The arithmetic bound is uniform in the actual flag size and is used only
when n=p. The two implications still hold at their separate, sharper thresholds. -/
theorem both_bounds {D p : ℕ} {H : Coordinates D} (S : SchurComparison D H)
    (L : CharacterComparison D H) (prime : p.Prime)
    {x w : Perm D} (ne : x≠w) (extra : 0<H.change p x w)
    (large : 2^14≤p) (flagSize : D≤12*((p-2).log2+1)-2) :
    (∃ wt χ, InRange p wt ∧ (L.simple p wt χ : ℤ)≠L.predicted p wt χ) ∧
    ∃ η ξ : YoungDiagram, η.card=p*triangle D ∧ ξ.card=p*triangle D ∧
      Principal p (triangle D) η ∧ Principal p (triangle D) ξ ∧
      (∀j, ξ.rowLen j-ξ.rowLen (j+1)<p) ∧ triangle D<p ∧
      S.rootOfUnity p (p*triangle D) η ξ < S.symmetricGroup p (p*triangle D) η ξ := by
  obtain ⟨bound,weight⟩ := james_threshold p D large flagSize
  refine ⟨lusztig_counterexample L prime bound ne extra,
    partition prime.pos bound.le x,partition prime.pos bound.le w,
    partition_card ..,partition_card ..,(principal_partition ..).1,(principal_partition ..).1,
    partition_restricted bound w,weight,?_⟩
  rw [S.ordinary_entry prime bound,S.modular_entry prime bound]
  exact strict_standard H ne extra

end MuThree.Application.James
