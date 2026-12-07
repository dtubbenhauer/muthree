import MuThree.BinaryGeometryLevels
import WebMu.Revised.RSKBumping

/-! §4B and Lemma 4D.1. Positions and flag labels below are one-based.
The boolean of an adjacent pair is true for weights 2,1 and false for 1,2.
A cut is aligned exactly when its signed boundary is a concatenation of
such complete pairs. -/
namespace MuThree.FlagLabels

def pairWeights : Bool → List Nat
  | true => [2,1]
  | false => [1,2]

def weights (signs : List Bool) := signs.flatMap pairWeights

theorem total_weights (b : List Bool) :
    (weights b).length = 2*b.length ∧ (weights b).sum=3*b.length := by
  induction b with
  | nil => decide
  | cons x xs ih =>
    change (pairWeights x ++ weights xs).length = _ ∧ (pairWeights x ++ weights xs).sum = _
    cases x <;> simp [pairWeights,ih.1,ih.2] <;> omega

def nextWeight (bs : List Bool) : Nat := if bs.head? = some true then 2 else 1

theorem even_prefix (bs : List Bool) (j : Nat) (h : j ≤ bs.length) :
    ((weights bs).take (2*j)).sum = 3*j := by
  induction j generalizing bs with
  | zero => simp
  | succ j ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      have ht : j ≤ bs.length := by simpa using h
      rw [Nat.mul_succ]
      change (List.take (2*j+2) (pairWeights b ++ weights bs)).sum = _
      cases b <;> simp [pairWeights, ih bs ht] <;> omega

theorem odd_prefix (bs : List Bool) (j : Nat) (h : j < bs.length) :
    ((weights bs).take (2*j+1)).sum = 3*j + nextWeight (bs.drop j) := by
  induction j generalizing bs with
  | zero =>
    cases bs with
    | nil => simp at h
    | cons b bs => cases b <;> rfl
  | succ j ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      have ht : j < bs.length := by simpa using h
      rw [Nat.mul_succ]
      change (List.take (2*j+2+1) (pairWeights b ++ weights bs)).sum = _
      cases b <;> simp [pairWeights, ih bs ht] <;> omega

/-- When a pair straddles the midpoint, reverse arrows on the whole boundary
if necessary. This is the orientation choice in the proof of Theorem 1C.1. -/
def normalize (bs : List Bool) :=
  if (bs.drop (bs.length/2)).head? = some true then bs else bs.map (!·)

theorem normalize_length (bs : List Bool) : (normalize bs).length=bs.length := by
  unfold normalize; split <;> simp

theorem midpoint_weight (bs : List Bool) (odd : bs.length%2=1) :
    nextWeight ((normalize bs).drop (bs.length/2))=2 := by
  unfold nextWeight normalize
  split
  · rename_i h; simp [h]
  · rename_i h
    rw [←List.map_drop,List.head?_map]
    cases he : (bs.drop (bs.length/2)).head? with
    | none =>
      have nil := List.head?_eq_none_iff.mp he
      have len := congrArg List.length nil
      simp at len
      omega
    | some b => cases b <;> simp_all

def dimension (bs : List Bool) : Nat := 3*bs.length - ((weights bs).take bs.length).sum

theorem normalized_dimension (bs : List Bool) : dimension (normalize bs) = 3*bs.length/2 := by
  let r := bs.length
  let j := r/2
  have hlen := normalize_length bs
  change 3*(normalize bs).length - ((weights (normalize bs)).take (normalize bs).length).sum = _
  rw [hlen]; change 3*r - ((weights (normalize bs)).take r).sum = _
  by_cases e : r%2=0
  · have hj : j ≤ (normalize bs).length := by dsimp [j,r]; omega
    have hr : r=2*j := by dsimp [j]; omega
    rw [show ((weights (normalize bs)).take r).sum=3*j from hr ▸ even_prefix _ j hj]
    dsimp [r,j] at *; omega
  · have hj : j < (normalize bs).length := by dsimp [j,r] at *; omega
    have hr : r=2*j+1 := by dsimp [j]; omega
    have hw := odd_prefix (normalize bs) j hj
    rw [←hr,midpoint_weight bs (by dsimp [r] at e; omega)] at hw
    rw [hw]; dsimp [r,j] at *; omega

/-- Logarithmic flag-size estimate for any aligned sign-pair list on the
previously formalized binary geometry. -/
theorem binary_dimension_bound (n : Nat) (hn : 4 ≤ n)
    (a : BinaryGeometry.Assignment (BinaryRail.wordFor n)) (bs : List Bool)
    (boundary : (weights bs).length = BinaryGeometry.numLegs a.stars) :
    dimension (normalize bs) ≤ 12*((n-2).log2+1)-2 := by
  have h := BinaryGeometry.binary_leg_bound n hn a
  rw [←boundary,(total_weights bs).1] at h
  rw [normalized_dimension]
  omega

open WebMu.Revised.RSKBumping

/-- k complete descending triples, with disjoint increasing value intervals. -/
def blocks : Nat → List Nat
  | 0 => []
  | k+1 => blocks k ++ [3*k+3,3*k+2,3*k+1]

def lastBlock (k : Nat) : Nat → List Nat
  | 0 => []
  | 1 => [3*k+1]
  | _+2 => [3*k+2,3*k+1]

def reversedTriples (D : Nat) := blocks (D/3) ++ lastBlock (D/3) (D%3)
def tableRow (i k : Nat) := (List.range k).map (fun j => 3*j+i)

theorem tableRow_succ (i k : Nat) : tableRow i (k+1) = tableRow i k ++ [3*k+i] := by
  simp [tableRow,List.range_succ]

theorem blocks_length (k : Nat) : (blocks k).length=3*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [blocks,ih]; omega

private theorem boundedRows (k i x : Nat) (hi : i ≤ 3) (hx : x ∈ tableRow i k) : x ≤ 3*k := by
  rcases List.mem_map.mp hx with ⟨n,hn,rfl⟩
  have hn := List.mem_range.mp hn; omega

def table (k : Nat) : List (List Nat) :=
  if k=0 then [] else [tableRow 1 k, tableRow 2 k, tableRow 3 k]

private theorem next_three (k : Nat) (hk : k≠0) :
    run (3*k+1) [3*k+3,3*k+2,3*k+1] ⟨table k,table k⟩ =
      ⟨table (k+1),table (k+1)⟩ := by
  let a := tableRow 1 k
  let b := tableRow 2 k
  let c := tableRow 3 k
  have ha {z} (hz:z∈a) := boundedRows k 1 z (by decide) hz
  have hb {z} (hz:z∈b) := boundedRows k 2 z (by decide) hz
  have hc {z} (hz:z∈c) := boundedRows k 3 z (by decide) hz
  have H₁ := rowInsert_append (3*k+3) a (fun z h => by have := ha h; omega)
  have H₂ := rowInsert_bump (3*k+2) (3*k+3) a [] (fun z h => by have := ha h; omega) (by omega)
  have H₃ := rowInsert_append (3*k+3) b (fun z h => by have := hb h; omega)
  have H₄ := rowInsert_bump (3*k+1) (3*k+2) a [] (fun z h => by have := ha h; omega) (by omega)
  have H₅ := rowInsert_bump (3*k+2) (3*k+3) b [] (fun z h => by have := hb h; omega) (by omega)
  have H₆ := rowInsert_append (3*k+3) c (fun z h => by have := hc h; omega)
  simp only [table,if_neg hk, Nat.add_one_ne_zero, if_false,tableRow_succ]
  change run _ _ ⟨[a,b,c],[a,b,c]⟩ = _
  simp only [run,step,WebMu.Revised.RSKBumping.insert, H₁,H₂,H₃,H₄,H₅,H₆,record]
  rfl

theorem complete_RSK (k : Nat) :
    computation (blocks k) = ⟨table k,table k⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold computation at ih ⊢
    rw [blocks,run_append,ih,blocks_length, Nat.add_comm 1]
    cases k with
    | zero => rfl
    | succ k => exact next_three _ (by omega)

def columnTable (k r : Nat) : List (List Nat) :=
  if r=0 then table k
  else if k=0 then (if r=1 then [[1]] else [[1],[2]])
  else [tableRow 1 k ++ [3*k+1],
    if r=1 then tableRow 2 k else tableRow 2 k ++ [3*k+2],tableRow 3 k]

theorem lower_label_RSK (D : Nat) :
    computation (reversedTriples D) =
      ⟨columnTable (D/3) (D%3),columnTable (D/3) (D%3)⟩ := by
  let k := D/3
  let r := D%3
  have h : computation (blocks k)=⟨table k,table k⟩ := complete_RSK k
  unfold computation at h ⊢
  change run _ (blocks k ++ lastBlock k r) _ = _
  rw [run_append,h,blocks_length,Nat.add_comm 1]
  have casesR : r=0 ∨ r=1 ∨ r=2 := by dsimp [r]; omega
  change run _ (lastBlock k r) _ = ⟨columnTable k r,columnTable k r⟩
  rcases casesR with hr|hr|hr
  · rw [hr]; rfl
  · rw [hr]
    by_cases hk : k=0
    · rw [hk]; rfl
    · have H := rowInsert_append (3*k+1) (tableRow 1 k)
        (fun z hz => by have := boundedRows k 1 z (by decide) hz; omega)
      simp [columnTable,table,hk,lastBlock,run,step,WebMu.Revised.RSKBumping.insert,H,record]
  · rw [hr]
    by_cases hk : k=0
    · rw [hk]; rfl
    · have H₁ := rowInsert_append (3*k+2) (tableRow 1 k)
        (fun z hz => by have := boundedRows k 1 z (by decide) hz; omega)
      have H₂ := rowInsert_bump (3*k+1) (3*k+2) (tableRow 1 k) []
        (fun z hz => by have := boundedRows k 1 z (by decide) hz; omega) (by omega)
      have H₃ := rowInsert_append (3*k+2) (tableRow 2 k)
        (fun z hz => by have := boundedRows k 2 z (by decide) hz; omega)
      simp [columnTable,table,hk,lastBlock,run,step,WebMu.Revised.RSKBumping.insert,H₁,H₂,H₃,record]

end MuThree.FlagLabels
