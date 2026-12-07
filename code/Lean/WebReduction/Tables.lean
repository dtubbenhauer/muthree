import WebReduction.Graph
import WebReduction.Fragments

namespace MuThree.Double.Diagram
open Fragments
abbrev RowTerm := Fin 23 × Int × Nat
abbrev Table := Std.HashMap (Nat × Int) Nat

def addEntry (p : Table) (k : Nat × Int) (v : Nat) := p.insert k (p.getD k 0 + v)

def addTable (p q : Table) : Table := q.fold addEntry p

/-- [2]=v+v⁻¹, [3]=v²+1+v⁻². -/
def quantum (p : Table) (circle : Bool) : Table :=
  p.fold (fun acc (j,d) c =>
    if circle then addEntry (addEntry (addEntry acc (j,d-2) c) (j,d) c) (j,d+2) c
    else addEntry (addEntry acc (j,d-1) c) (j,d+1) c) {}

def circles (p : Table) : Nat → Table
  | 0 => p
  | k+1 => quantum (circles p k) true

def atLeaf (b : Nat) (a : Graph) : Option Table := do
  let canon ← terminal b a
  if b=0 then
    if canon.isEmpty then return addEntry {} (0,0) 1 else none
  else
    let j ← states.idxOf? canon
    return addEntry {} (j,0) 1

abbrev Cache := Std.HashMap (Nat × Graph) (Option Table)

abbrev Visit := Graph → Cache → Option Table × Cache

def follow (visit : Visit) (child : Option (Graph × Nat)) (cache : Cache) : Option Table × Cache :=
  match child with
  | none => (none,cache)
  | some (g,k) => let (v,after) := visit g cache; (v.map (fun t => circles t k),after)

/-- Apply the digon, square, or irreducible-web rule in the boundary-fixed basis. -/
def resolve (b : Nat) (g : Graph) (visit : Visit) (cache : Cache) : Option Table × Cache :=
  match chooseFace b g with
  | none => (atLeaf b g,cache)
  | some f =>
    let (u,after) := follow visit (smooth b g f false) cache
    if f.length=2 then (u.map (fun t => quantum t false),after)
    else
      let (v,last) := follow visit (smooth b g f true) after
      ((do return addTable (←u) (←v)),last)

/-- Total memoized graph reduction. The cache key includes the exact
remaining fuel. An absent terminal or insufficient depth fails the check. -/
def evaluate (b : Nat) : Nat → Visit
  | 0,_,cache => (none,cache)
  | k+1,g,cache =>
    match cache.get? (k,g) with
    | some v => (v,cache)
    | none =>
      let (v,after) := resolve b g (evaluate b k) cache
      (v,after.insert (k,g) v)

def bracket (b : Nat) (a : Graph) : Option Table :=
  if valid b a then (evaluate b (a.size/3+2) a {}).1 else none

/-- Normalize the coefficients in numeric state and exponent order.
The explicit bound check in agrees excludes an out-of-range basis index. -/
def rowOf (p : Table) : List RowTerm :=
  (p.toList.mergeSort (fun x y => decide (x.1.1 < y.1.1 ∨
      (x.1.1 = y.1.1 ∧ x.1.2 ≤ y.1.2)))).map fun ((j,d),c) => (Fin.ofNat 23 j,d,c)

def agrees (p : Table) (row : List RowTerm) : Bool :=
  p.toList.all (fun (k,_) => k.1 < 23) && decide (rowOf p = row)

def plugBracket (s : Fin 23) (part : Graph) (n : Nat) : Option Table := do
  let (a,k) ← plug states[s.val]! part n
  let p ← bracket n a
  return circles p k

def checkPiece (s : Fin 23) (part : Graph) (n : Nat) (row : List RowTerm) : Bool :=
  ((plugBracket s part n).map (agrees · row)).getD false

theorem recovered {t : Option Table} {row : List RowTerm} (h : (t.map (agrees · row)).getD false = true) :
    t.map rowOf = some row := by
  cases t with
  | none => contradiction
  | some p =>
    simp [agrees] at h
    simpa using h.2

end MuThree.Double.Diagram
