import Std

/-! Equation (3B.1) and the first assertion of Lemma 3F.4. The mark at
each end determines a vector; a middle mark acts by the specified
unitriangular matrix on the two orientation counts. -/
namespace MuThree.Ladder

abbrev Row := Nat × Nat

def initial (top : Bool) : Row := if top then (1,2) else (2,1)
def rung (v : Row) (top : Bool) : Row :=
  if top then (v.1,v.1+v.2) else (v.1+v.2,v.2)
def finish (v : Row) (top : Bool) := if top then 2*v.1+v.2 else v.1+2*v.2

def value (left : Bool) (middle : List Bool) (right : Bool) :=
  finish (middle.foldl rung (initial left)) right

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib n+fib (n+1)

theorem fib_mono (n : Nat) : fib n ≤ fib (n+1) := by
  cases n with
  | zero => decide
  | succ n => rw [show n+1+1=n+2 by omega, fib];omega

def Within (v : Row) (j : Nat) :=
  (v.1≤fib (j+2) ∧ v.2≤fib (j+3)) ∨ (v.2≤fib (j+2) ∧ v.1≤fib (j+3))

private theorem preserve (v : Row) (j : Nat) (h : Within v j) (s : Bool) :
    Within (rung v s) (j+1) := by
  have m := fib_mono (j+2)
  change fib (j+2)≤fib (j+3) at m
  have z : fib (j+4)=fib (j+2)+fib (j+3) := rfl
  cases s <;> rcases h with ⟨a,b⟩|⟨a,b⟩ <;> simp [Within,rung,Nat.add_assoc] <;> omega

theorem rows (middle : List Bool) (v : Row) (j : Nat) (h : Within v j) :
    Within (middle.foldl rung v) (j+middle.length) := by
  induction middle generalizing v j with
  | nil => simpa using h
  | cons s tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih _ _ (preserve _ _ h s)

theorem maximum_bound (l : Bool) (ms : List Bool) (r : Bool) :
    value l ms r ≤ fib (ms.length+5) := by
  have h := rows ms (initial l) 0 (by cases l <;> simp [Within,initial,fib])
  simp only [Nat.zero_add] at h
  let v := ms.foldl rung (initial l)
  have eq : fib (ms.length+5)=2*fib (ms.length+3)+fib (ms.length+2) := by
    change fib (ms.length+3)+(fib (ms.length+2)+fib (ms.length+3))=_
    omega
  have mon := fib_mono (ms.length+2)
  change fib (ms.length+2) ≤ fib (ms.length+3) at mon
  change Within v ms.length at h
  change finish v r ≤ _
  rw [eq]; cases r <;> rcases h with ⟨a,b⟩|⟨a,b⟩ <;> simp [finish] <;> omega

def alternating : Nat → List Bool
  | 0 => []
  | j+1 => alternating j ++ [j%2==1]

theorem alternating_length (j : Nat) : (alternating j).length=j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [alternating,ih]

theorem alternating_row (j : Nat) :
  (alternating j).foldl rung (initial true) =
    if j%2=0 then (fib (j+2),fib (j+3)) else (fib (j+3),fib (j+2)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [alternating,List.foldl_append,List.foldl_cons,List.foldl_nil,ih]
    have h : fib (j+4) = fib (j+2)+fib (j+3) := rfl
    rcases Nat.mod_two_eq_zero_or_one j with e|e
    · simp [e,rung,show (j+1)%2=1 by omega,h]
    · simp [e,rung,show (j+1)%2=0 by omega,h,Nat.add_comm]

theorem maximum_attained (j : Nat) :
    value true (alternating j) (j%2==1) = fib (j+5) := by
  have h : fib (j+5)=fib (j+3)+(fib (j+2)+fib (j+3)) := rfl
  rw [value,alternating_row,h]
  rcases Nat.mod_two_eq_zero_or_one j with e|e <;> simp [e,finish] <;> omega

theorem all_top (j : Nat) : value true (List.replicate j true) true=j+4 := by
  have growth (k a b : Nat) :
      (List.replicate k true).foldl rung (a,b)=(a,k*a+b) := by
    induction k generalizing b with
    | zero => simp
    | succ k ih => simp [List.replicate_succ,rung,ih,Nat.succ_mul,Nat.add_assoc]
  simp [value,initial,growth,finish]
  omega

end MuThree.Ladder
