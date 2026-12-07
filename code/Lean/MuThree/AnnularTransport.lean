import Std
/-! Appendix B, lines 3053–3098. A row stores its total thickness and the
number of labels ≤ j at each integer j. These are the cumulative entries
of the periodic Schur matrix. Selecting the smallest or largest k labels
therefore has a deterministic action, including at a seam. -/
namespace MuThree.Annular

structure Row where
  mass : Nat
  below : Int → Nat

def vacant : Row := ⟨0,fun _ => 0⟩
def block (a : Int) (k : Nat) : Row := ⟨k,fun j => if a≤j then k else 0⟩
def plus (a b : Row) : Row := ⟨a.mass+b.mass,fun j=>a.below j+b.below j⟩

theorem row_ext {x y : Row} (m : x.mass=y.mass) (h : ∀j,x.below j=y.below j) : x=y := by
  cases x; cases y; cases m; congr 1; exact funext h

@[simp] theorem vacant_plus (r : Row) : plus vacant r=r := by
  apply row_ext <;> simp [plus,vacant]
@[simp] theorem plus_vacant (r : Row) : plus r vacant=r := by
  apply row_ext <;> simp [plus,vacant]
theorem plus_assoc (r s t : Row) : plus (plus r s) t=plus r (plus s t) := by
  apply row_ext <;> simp [plus,Nat.add_assoc]
theorem plus_comm (r s : Row) : plus r s=plus s r := by
  apply row_ext <;> simp [plus,Nat.add_comm]
theorem block_add (a : Int) (r s : Nat) : block a (r+s)=plus (block a r) (block a s) := by
  apply row_ext
  · rfl
  · intro j; simp [block,plus]; split <;> simp

abbrev State := Nat → Row

def deposit (s : State) (i : Nat) (a : Int) (k : Nat) : State :=
  fun j => if j=i then plus (s i) (block a k) else s j

theorem deposit_split (s : State) (i : Nat) (a : Int) (r k : Nat) :
    deposit s i a (r+k)=deposit (deposit s i a r) i a k := by
  funext j; by_cases h : j=i <;> simp [deposit,h,block_add,plus_assoc]

def taken (forward : Bool) (r : Row) (k : Nat) (j : Int) : Nat :=
  if forward then min k (r.below j) else r.below j-(r.mass-k)

/-- Apply one printed move. Changing a label by δ changes its cumulative
threshold by −δ. Forward and backward seam crossings use −1 and +1. -/
def transfer (forward : Bool) (src dst k : Nat) (δ : Int) (s : State) : State :=
  let r := s src
  let n := min k r.mass
  fun i => if i=src then ⟨r.mass-n,fun j=>r.below j-taken forward r n j⟩
    else if i=dst then plus (s i) ⟨n,fun j=>taken forward r n (j-δ)⟩ else s i

def Eligible (forward : Bool) (r : Row) (a : Int) : Prop :=
  (∀ j,r.below j≤r.mass) ∧
  if forward then ∀j<a,r.below j=0 else ∀j, a≤j → r.below j=r.mass

theorem vacant_eligible (f : Bool) (a : Int) : Eligible f vacant a := by
  cases f <;> simp [Eligible,vacant]

theorem block_eligible {f : Bool} {z a : Int} (k : Nat)
    (ord : if f then a≤z else z≤a) : Eligible f (block z k) a := by
  constructor
  · intro j; simp only [block]; split <;> omega
  · cases f <;> simp only [Bool.false_eq_true,↓reduceIte,block] at *
    · intro j hj; rw [if_pos (by omega)]
    · intro j hj; rw [if_neg (by omega)]

theorem plus_eligible {f : Bool} {r s : Row} {a : Int}
    (hr : Eligible f r a) (hs : Eligible f s a) : Eligible f (plus r s) a := by
  refine ⟨fun j=>Nat.add_le_add (hr.1 j) (hs.1 j),?_⟩
  cases f <;> intro j h <;> simp only [plus,hr.2 j h,hs.2 j h,Nat.add_zero]

theorem homogeneous {f s src dst a} (k : Nat) (δ : Int) (ne : src≠dst)
    (ok : Eligible f (s src) a) :
    transfer f src dst k δ (deposit s src a k)=deposit s dst (a+δ) k := by
  have take (j : Int) : taken f (plus (s src) (block a k)) k j = if a≤j then k else 0 := by
    obtain ⟨bd,extreme⟩ := ok
    cases f <;> simp only [taken,block,plus,Bool.false_eq_true,↓reduceIte] at *
    · by_cases h : a≤j
      · simp [h,extreme j h]
      · simp [h,Nat.sub_eq_zero_of_le (bd j)]
    · by_cases h : a≤j
      · simp [h]
      · simp [h,extreme j (by omega)]
  have enough : min k (plus (s src) (block a k)).mass=k := by simp [plus,block]
  funext i
  by_cases isSrc : i=src
  · subst i
    simp only [transfer,deposit,if_neg ne,ite_true,enough]
    apply row_ext
    · simp [plus,block]
    · intro j
      change (plus (s src) (block a k)).below j-taken f (plus (s src) (block a k)) k j=_
      rw [take]; simp [plus,block]
  · by_cases isDst : i=dst
    · subst i
      simp only [transfer,deposit,if_neg isSrc,ite_true,enough]
      apply row_ext
      · rfl
      · intro j
        change (s dst).below j + taken f (plus (s src) (block a k)) k (j-δ) = (s dst).below j + (block (a+δ) k).below j
        rw [take]
        unfold block
        by_cases h : a+δ≤j
        · simp [h,show a≤j-δ by omega]
        · simp [h,show ¬a≤j-δ by omega]
    · simp [transfer,deposit,isSrc,isDst]

/-- k consecutive internal moves with no seam or thickness change. -/
def forwardRun (s : State) (start q n : Nat) : State :=
  match q with
  | 0 => s
  | k+1 => transfer true (start+k) (start+k+1) n 0 (forwardRun s start k n)

def backwardRun (s : State) (start q n : Nat) : State :=
  match q with
  | 0 => s
  | k+1 => transfer false (start-k) (start-k-1) n 0 (backwardRun s start k n)

theorem forward_run (s : State) (start q n : Nat) (a : Int)
    (ok : ∀i,start≤i → i<start+q → Eligible true (s i) a) :
    forwardRun (deposit s start a n) start q n = deposit s (start+q) a n := by
  induction q with
  | zero => rfl
  | succ k ih =>
    rw [forwardRun,ih (fun i lo hi => ok i lo (by omega)),homogeneous]
    · simp [Nat.add_assoc]
    · omega
    · apply ok <;> omega

theorem backward_run (s : State) (start q n : Nat) (a : Int) (enough : q≤start)
    (ok : ∀i,start-q<i → i≤start → Eligible false (s i) a) :
    backwardRun (deposit s start a n) start q n = deposit s (start-q) a n := by
  induction q with
  | zero => rfl
  | succ k ih =>
    rw [backwardRun,ih (by omega) (fun i lo hi => ok i (by omega) hi),homogeneous]
    · simp [Nat.sub_sub]
    · omega
    · apply ok <;> omega

end MuThree.Annular
