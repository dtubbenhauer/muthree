import MuThree.OrdinaryLadder

namespace MuThree.Ladder

/-- Numerator and denominator of a finite regular continued fraction.
The input [] is the primitive pair (1,0) for infinity. -/
def fraction : List Nat→Nat×Nat
  | [] => (1,0)
  | a::ds => let f := fraction ds; (a*f.1+f.2,f.1)

def contStep (v : Row) (a : Nat) : Row := (v.1*a+v.2,v.1)

private theorem cont_eval (ds : List Nat) (x y : Nat) :
    (ds.foldl contStep (x,y)).1=x*(fraction ds).1+y*(fraction ds).2 := by
  induction ds generalizing x y with
  | nil => simp [fraction]
  | cons a ds ih =>
    simp only [List.foldl_cons,contStep,ih,fraction]
    grind

def swapIf (u : Bool) (v : Row) := if u then v else (v.2,v.1)

def nextSign (s : Bool) : List Nat→Bool
  | [] => s
  | _::ds => nextSign (!s) ds

def alternatingWord (s : Bool) : List Nat→List Bool
  | [] => []
  | a::ds => List.replicate a s ++ alternatingWord (!s) ds

theorem word_size (s : Bool) (ds : List Nat) : (alternatingWord s ds).length=ds.sum := by
  induction ds generalizing s with
  | nil => rfl
  | cons a ds ih => simp [alternatingWord,ih]

private theorem rung_run (a : Nat) (x y : Nat) (s : Bool) :
    (List.replicate a s).foldl rung (x,y) = if s then (x,y+a*x) else (x+a*y,y) := by
  induction a generalizing x y with
  | zero => cases s <;> simp
  | succ a ih =>
    cases s <;> simp [List.replicate_succ,rung,ih,Nat.add_mul] <;> omega

private theorem marked_eval (ds : List Nat) (s : Bool) (v : Row) :
    (alternatingWord s ds).foldl rung (swapIf s v)=swapIf (nextSign s ds) (ds.foldl contStep v) := by
  induction ds generalizing s v with
  | nil => rfl
  | cons a ds ih =>
    obtain ⟨x,y⟩ := v
    have current : (List.replicate a s).foldl rung (swapIf s (x,y)) = swapIf (!s) (contStep (x,y) a) := by
      cases s <;> simp [swapIf,rung_run,contStep,Nat.mul_comm,Nat.add_comm]
    simp [alternatingWord,List.foldl_append,current,ih,nextSign]

private theorem last_pick (s : Bool) (r : Row) :
    finish r s = (swapIf (!s) ((List.replicate 2 s).foldl rung r)).1 := by
  obtain ⟨x,y⟩ := r
  cases s <;> simp [finish,swapIf,rung] <;> omega

private theorem concat_word (s : Bool) (a b : List Nat) :
    alternatingWord s (a++b)=alternatingWord s a++alternatingWord (nextSign s a) b ∧
    nextSign s (a++b)=nextSign (nextSign s a) b := by
  induction a generalizing s with
  | nil => simp [alternatingWord,nextSign]
  | cons j js ih => simp [alternatingWord,nextSign,(ih (!s)).1,(ih (!s)).2,List.append_assoc]

/-- The transfer scalar is the continued-fraction numerator. Removing two
copies of the first and last matrix uses the actual left and right end
marks. This gives exactly sum(a_j)−1 flowers in the case of two or more
digits. -/
theorem continued_fraction_chain (a b : Nat) (ds : List Nat) (left : 2≤a) (right : 2≤b) :
    ∃ middle : List Bool,∃ endMark : Bool,
      value true middle endMark=(fraction (a::(ds++[b]))).1 ∧
      middle.length+3=(a::(ds++[b])).sum-1 := by
  let z := nextSign false ds
  let middle := List.replicate (a-2) true ++ alternatingWord false ds ++ List.replicate (b-2) z
  refine ⟨middle,z,?_,?_⟩
  · let digits := a::(ds++[b])
    have full := marked_eval digits true (1,0)
    have num := cont_eval digits 1 0
    have endSign : nextSign true digits= !z := by simp [digits,nextSign,(concat_word false ds [b]).2,z]
    have word : alternatingWord true digits=List.replicate 2 true++middle++List.replicate 2 z := by
      change List.replicate a true++alternatingWord false (ds++[b])=_
      rw [(concat_word false ds [b]).1]
      have reps (i j : Nat) (b : Bool) : List.replicate i b++List.replicate j b=List.replicate (i+j) b := by
        induction i with
        | zero => simp
        | succ i ih => simp [List.replicate_succ,ih,show i+1+j=(i+j)+1 by omega]
      have first : List.replicate a true=List.replicate 2 true++List.replicate (a-2) true := by
        rw [reps];congr 1;omega
      have last : List.replicate b z=List.replicate (b-2) z++List.replicate 2 z := by
        rw [reps,Nat.sub_add_cancel right]
      change List.replicate a true++(alternatingWord false ds++(List.replicate b z++[]))=_
      rw [List.append_nil]
      rw [first,last];simp [middle,List.append_assoc]
    rw [endSign,word] at full
    have invert (b : Bool) (v : Row) : swapIf b (swapIf b v)=v := by cases b <;> simp [swapIf]
    have eq := congrArg (fun v=>(swapIf (!z) v).1) full
    dsimp only at eq
    rw [invert] at eq
    rw [num] at eq
    rw [value,last_pick]
    simpa [List.foldl_append,initial,swapIf,rung] using eq
  · have e (ls : List Nat) : (ls++[b]).sum=ls.sum+b := by
      induction ls with
      | nil => simp
      | cons a as ih => simp [ih];omega
    simp [middle,word_size,e];omega

theorem denominator_complement (a : Nat) (ds : List Nat) :
    (fraction (1::a::ds)).1=(fraction ((a+1)::ds)).1 ∧
    (fraction ((a+1)::ds)).2+(fraction (1::a::ds)).2=(fraction (1::a::ds)).1 := by
  simp [fraction];grind

theorem absorb_last_one (a : Nat) (ds : List Nat) : fraction (ds++[a,1])=fraction (ds++[a+1]) := by
  induction ds with
  | nil => simp [fraction]
  | cons x xs ih => simp [fraction,ih]

end MuThree.Ladder
