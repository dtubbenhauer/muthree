import MuThree.FlagMasks

/-! The integral calculation of §4E on a sparse multivariate polynomial.
Exponents label monomials in the order X₁,…,Xₙ.  For powers a>b the
divided difference of Xᵢᵃ Xⱼᵇ is the sum of monomials with exponents
(a−1−k,b+k), 0 ≤ k < a−b. Swapping a,b negates that sum. -/
namespace MuThree.FlagMasks
abbrev Polynomial (n : Nat) := List (Row n × Int)

def stepTypes : List (Gate n) → List Bool → Row n → List (Gate n × Bool × Bool)
  | g::gs, take::bs, p =>
    (g, decide (p[g.a] < p[g.b]), take)::stepTypes gs bs (if take then swapped g p else p)
  | _,_,_ => []

def changePair (e : Row n) (g : Gate n) (x y : Nat) : Row n := (e.set g.a x).set g.b y

def monomialAction (g : Gate n) (multiply : Bool) (e : Row n) (c : Int) : Polynomial n :=
  let a := e[g.a]
  let b := e[g.b]
  if multiply then [(changePair e g (a+1) b,c),(changePair e g a (b+1),-c)]
  else (List.range (max a b - min a b)).map fun k =>
    (changePair e g (max a b-1-k) (min a b+k),if a>b then c else -c)

def addTerm (t : Row n × Int) : Polynomial n → Polynomial n
  | [] => if t.2=0 then [] else [t]
  | u::us => if u.1=t.1 then
      if u.2+t.2=0 then us else (u.1,u.2+t.2)::us
    else u::addTerm t us

def act (moves : List (Gate n × Bool)) (p : Polynomial n) : Polynomial n :=
  moves.foldr (fun (g,mul) q => (q.flatMap fun (e,c) => monomialAction g mul e c).foldl
    (fun acc t => addTerm t acc) []) p

def top (x : Row n) : Row n := Vector.ofFn fun i =>
  ((List.finRange n).filter fun j => i<j && x[i]>x[j]).length

def maskOperator (steps : List (Gate n × Bool × Bool)) := steps.map fun (g,up,take) =>
  (g,up && !take)

def parabolicOperator (steps : List (Gate n × Bool × Bool)) :=
  (steps.filter fun (_,_,take) => take).map fun (g,_,_) => (g,false)

def endpoint (w : List (Gate n)) := w.foldl (fun p g => swapped g p) (identity n)

def conditions (w : List (Gate n)) (bs : List Bool) (x high : Row n) : Bool :=
  let steps := stepTypes w bs (identity n)
  let op := maskOperator steps
  endpoint w == high && (top high).toList.sum == w.length &&
  steps.all (fun (_,up,take) => !take || up) &&
  op.all (fun (g,mul) => mul || x[g.a]>x[g.b]) &&
  op.length == 2*(op.filter Prod.snd).length + (top x).toList.sum

def results (w : List (Gate n)) (bs : List Bool) (x : Row n) :=
  let steps := stepTypes w bs (identity n)
  let p := [(top x,(1:Int))]
  (act (maskOperator steps) p, act (parabolicOperator steps) p)

def upper3 : Row 13 := #v[4,6,7,1,10,12,2,13,3,8,9,11,5]
def upper4 : Row 18 := #v[6,9,2,12,3,4,5,14,1,18,7,8,15,16,10,17,11,13]

/-- Both words are reduced, all selected steps ascend, each divided difference
lies in the lower parabolic and the operator degree equals minus its length. -/
theorem forms_conditions : conditions word3 mask3 low3 upper3 = true ∧
    conditions word4 mask4 low4 upper4 = true := by native_decide

theorem two_flower_integral :
    results word3 mask3 low3 = ([(Vector.replicate 13 0,-3)],[(Vector.replicate 13 0,1)]) := by
  native_decide

theorem three_flower_integral :
    results word4 mask4 low4 = ([(Vector.replicate 18 0,4)],[(Vector.replicate 18 0,1)]) := by
  native_decide

end MuThree.FlagMasks
