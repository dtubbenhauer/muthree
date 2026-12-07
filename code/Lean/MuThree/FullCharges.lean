import MuThree.AffinePairProduct

/-! Example 7C.3, main.tex 2681–2686. Full, not restricted,
Kostka–Foulkes coefficients from Bryan–Jing, "An iterative formula for
the Kostka–Foulkes polynomials", Corollary 2.8 in the journal edition
(DOI 10.1007/s10801-021-01018-w). The formula is independent of Sage's
fermionic implementation; it adds a horizontal strip at each stage. -/
namespace MuThree.Affine.FullCharges

/-- Add precisely k boxes. Interlacing the next row between its old
value and the old value of the preceding row is the horizontal-strip
condition. A new trailing row is retained precisely when nonempty. -/
def strips : List Nat → Nat → Nat → List (List Nat)
  | [],bound,k => if k ≤ bound then [if k=0 then [] else [k]] else []
  | b::bs,bound,k =>
    if b ≤ bound then (List.range (min k (bound-b)+1)).flatMap (fun j=>
      (strips bs b (k-j)).map ((b+j)::·)) else []

def interlaced (base : List Nat) (k : Nat) := strips base (base.headD 0+k) k

/-- Remove the ith row and increment the preceding ones, with i zero-based. -/
def removed (l : List Nat) (i : Nat) := ((l.take i).map (·+1))++l.drop (i+1)

def isShape (l : List Nat) := l.all (·>0) && (l.zip l.tail).all (fun z=>z.1≥z.2)

def next (c n : Nat) (previous : List Nat→Nat→Int) (l : List Nat) (d : Nat) : Int :=
  if !isShape l || l.sum ≠ c*(n+1) || l.length>n+1 then 0
  else if l=List.replicate (n+1) c then if d=0 then 1 else 0
  else ((List.range l.length).map (fun i=>
    let b := l[i]?.getD 0
    let k := b-c-i
    if c+i ≤ b && k ≤ d then
      let row:=((interlaced (removed l i) k).map (fun v=>previous v (d-k))).sum
      if i%2=0 then row else -row
    else 0)).sum

def base (l : List Nat) (d : Nat) : Int := if l=[] ∧ d=0 then 1 else 0

def coefficient (c : Nat) : Nat → List Nat → Nat → Int
  | 0 => base
  | n+1 => next c n (coefficient c n)

/-- The coefficientwise form of the published recursion, at arbitrary
positive constant content (c^n), all upper shapes and all degrees.
A partition with more than n rows cannot dominate (c^n); one with at
most n rows and size cn always does. Out-of-domain arrays encode zero. -/
structure Iteration (K : Nat→Nat→List Nat→Nat→Int) : Prop where
  empty (c) (positive : 0<c) : K c 0=base
  pieri (c n) (positive : 0<c) : K c (n+1)=next c n (K c n)

theorem computes {K} (H : Iteration K) (c n : Nat) (positive : 0<c) :
    K c n=coefficient c n := by
  induction n with
  | zero=>exact H.empty c positive
  | succ n ih=>rw [H.pieri c n positive,ih];rfl

def shape := [6,6,5,4,3,2,1]

/-- The same shifted shape and selected-tableau histogram as in §7C. -/
theorem shape_and_selected :
    (((List.range 9).map (fun i=>(shiftedShape 4 i).toNat)).filter (0<·))=shape ∧
    [12,13,15,16].map (fun j=>PairedChoices.histogram 9 2 (j-12))=[1,3,1,3] := by
  native_decide

theorem four_values {K} (H : Iteration K) :
    [12,13,15,16].map (K 3 9 shape)=[25,59,255,469] := by
  rw [computes H 3 9 (by decide)]
  native_decide

end MuThree.Affine.FullCharges
