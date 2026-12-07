import MuThree.StripMassContraction

/-! The matching dots pair the two exposed ends with the same marked corner.
The triples below are (first wire, second wire, sign of the first boundary
letter). Pairs are obtained from the clockwise boundary used by tensor_mass:
remove adjacent equal gray labels, so the same order also covers the cup
crossing the initial cut. The opposite signs make the pigments agree; the
first tensor label is the cup exponent. -/
namespace MuThree.StripMass.Matching
open MuThree.StripMass MuThree.StripMass.Norm

abbrev Cup := Nat × Nat × Bool
def singleCups : List Cup :=
  [(1,0,false),(2,3,true),(5,7,false),(10,11,true),(9,8,false),(4,6,false)]
def leftCups : List Cup := [(4,3,false),(5,6,true),(10,9,false),(7,8,false)]
def middleCups : List Cup := [(6,7,false),(8,9,true),(11,10,false)]
def rightCups : List Cup := [(3,4,false),(5,6,true),(7,8,false),(11,12,true),(10,9,false)]

theorem cover_free_boundary : ∀ (pc : Piece × List Cup),
    pc ∈ [(single,singleCups),(leftCap,leftCups),(middleCell,middleCups),(rightCap,rightCups)] →
    ((pc.2.flatMap (fun (i,j,_) => [i,j])).mergeSort = (freeWires pc.1).mergeSort) := by
  intro pc h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> native_decide

def mixedTransfer (p : Piece) (cups : List Cup) : Hist :=
  enumerate p (fun w d out =>
    if cups.all (fun (a,b,_) => w[a]! == w[b]!) then
      let i := indexCut w p.west
      let j := indexCut w p.east
      let e := d + (if p.west.isEmpty then 0 else potential i) -
        (if p.east.isEmpty then 0 else potential j) +
        (cups.map (fun (a,_,s) => (label s w[a]! : Int))).sum
      let k := (i,j,e)
      if e≤2 then out.insert k (out.getD k 0+1) else out
    else out) p.vertices (Array.replicate p.wires 3) 0 ∅

def singleH := mixedTransfer single singleCups
def leftH := mixedTransfer leftCap leftCups
def rightH := mixedTransfer rightCap rightCups
def matrix := rowsOf (mixedTransfer middleCell middleCups)
def r : Column := fun (i,d) => rightH.getD (i.val,0,(d.val:Int)) 0
def g := minus (applyRows matrix r) r
def it : Nat → Column → Column
  | 0,x => x
  | k+1,x => applyRows matrix (it k x)
def shut := closeWith leftH

attribute [local irreducible] singleH leftH rightH matrix Norm.singleH Norm.leftH Norm.rightH Norm.matrixRows
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem single_mixed : singleH.getD (0,0,0) 0=1 ∧ singleH.getD (0,0,2) 0=13 := by native_decide

theorem identities :
    (∀ i : Fin 729, ∀ d : Fin 3, applyRows matrix g (i,d)=g (i,d)) ∧
    shut 0 r=1 ∧ shut 2 r=21 ∧ shut 0 g=0 ∧ shut 2 g=8 := by native_decide

private theorem diff (k : Nat) : minus (it (k+1) r) (it k r)=g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change minus (applyRows _ _) (applyRows _ _) = _
    rw [←apply_sub,ih]
    funext (i,d); exact identities.1 i d

theorem all_top_mixed (k : Nat) : shut 0 (it k r)=1 ∧ shut 2 (it k r)=8*((k:Int)+2)+5 := by
  induction k with
  | zero => exact ⟨identities.2.1,identities.2.2.1⟩
  | succ k ih =>
    have e := congrArg (closeWith leftH 0) (diff k)
    have f := congrArg (closeWith leftH 2) (diff k)
    rw [shut_sub] at e f
    change shut 0 (it (k+1) r)-shut 0 (it k r)=shut 0 g at e
    change shut 2 (it (k+1) r)-shut 2 (it k r)=shut 2 g at f
    rw [ih.1,identities.2.2.2.1] at e
    rw [ih.2,identities.2.2.2.2] at f
    rw [Int.natCast_succ]; omega

/-- Constant and second squared-coordinate moments for a product of n cups.
For a cup, sum of squares is 1+v²+v⁴. A fork applied to one input has
two different output words of weights 1 and v, and different inputs have
disjoint output words; it therefore multiplies the norm by 1+v². -/
def cupNorm : Nat → Int × Int
  | 0 => (1,0)
  | n+1 => let x := cupNorm n; (x.1,x.2+x.1)
def forkNorm : Nat → Int × Int → Int × Int
  | 0,x => x
  | n+1,x => let a := forkNorm n x; (a.1,a.2+a.1)

theorem cups (n : Nat) : cupNorm n=(1,(n:Int)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cupNorm,ih]; rfl

theorem forks (n : Nat) (a b : Int) : forkNorm n (a,b)=(a,b+(n:Int)*a) := by
  induction n with
  | zero => simp [forkNorm]
  | succ n ih => rw [forkNorm,ih]; simp [Int.add_mul,Int.add_assoc]

def correctedNorm (k : Nat) :=
  let n := k+2
  let wm := (shut 0 (it k r),shut 2 (it k r))
  let ww := (Norm.shut 0 (Norm.it k Norm.r),Norm.shut 2 (Norm.it k Norm.r))
  let rr := cupNorm (3*n+3)
  forkNorm (3*n+3) (ww.1-2*wm.1+rr.1,ww.2-2*wm.2+rr.2)

attribute [local irreducible] shut it Norm.shut Norm.it

theorem forked_moments (k : Nat) :
    correctedNorm k = (1,firstMoment k) ∧ firstMoment k=169*3^k+9*((k:Int)+2)-2 := by
  obtain ⟨_,hf⟩ := all_top_first_moment k
  refine ⟨?_,hf⟩
  simp only [correctedNorm]
  rw [(all_top_mixed k).1,(all_top_mixed k).2,(Norm.all_top_norm k).1,(Norm.all_top_norm k).2,cups,forks,hf]
  apply Prod.ext
  · rfl
  · change 169*3^k+19*((k:Int)+2)+2-2*(8*((k:Int)+2)+5) +
        ((3*(k+2)+3:Nat):Int) + ((3*(k+2)+3:Nat):Int)*1 =
        169*3^k+9*((k:Int)+2)-2
    generalize (3:Int)^k = t
    omega

theorem single_forked_moments :
    let ww := (Norm.singleH.getD (0,0,0) 0,Norm.singleH.getD (0,0,2) 0)
    let wm := (singleH.getD (0,0,0) 0,singleH.getD (0,0,2) 0)
    let rr := cupNorm 6
    forkNorm 6 (ww.1-2*wm.1+rr.1,ww.2-2*wm.2+rr.2)=
      (1,singleHistogram.getD (0,0,1) 0) := by
  dsimp only
  rw [Norm.single_norm.1,Norm.single_norm.2,single_mixed.1,single_mixed.2,
    cups,forks,single_cell_coefficients.2]; decide

/-- After the signed-to-positive forks, the degree-one mass of W−R equals
that of W: a fork adds one to the degree-one mass per constant term; each
of the matching cups contributes a single degree-one coordinate. -/
def firstFork : Nat → Int × Int → Int × Int
  | 0,x => x
  | n+1,x => let a := firstFork n x; (a.1,a.2+a.1)

theorem firstFork_correct (n : Nat) (a b : Int) :
    firstFork n (a,b)=(a,b+(n:Int)*a) := by
  induction n with
  | zero => simp [firstFork]
  | succ n ih => rw [firstFork,ih]; simp [Int.add_mul,Int.add_assoc]

theorem signed_first_moment_cancellation (k : Nat) :
    let p := 3*(k+2)+3
    let a := dot (left 0) (suffix k).1
    firstFork p (a-1,firstMoment k-(p:Int))=(1,firstMoment k) := by
  dsimp only; rw [firstFork_correct,(all_top_first_moment k).1]
  simp

end MuThree.StripMass.Matching
