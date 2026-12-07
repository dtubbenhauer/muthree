import MuThree.OrdinaryAxialRoutes

namespace MuThree.Ladder.Axial
open Graph

def markPort (a : Lane→Bool) (c : Int) : Port := (a (.top c),a (.bottom c))

def packTail (a : Lane→Bool) (start : Int) : (k : Nat)→Tail k
  | 0 => .endCap (a .rightDirect,a .rightOuter)
  | k+1 => .rung (a (.across start)) (markPort a start) (packTail a (start+1) k)

def pack (ds : List Bool) (a : Lane→Bool) : Diagram ds :=
  (((a .leftDirect,a .leftOuter),markPort a 1),packTail a 2 ds.length)

def lastCap : {k : Nat}→Tail k→Cap
  | _,.endCap c => c
  | _,.rung _ _ t => lastCap t

def entry : {k : Nat}→Tail k→Nat→Bool×Port
  | _,.endCap _,_ => (false,(false,false))
  | _,.rung v p _,0 => (v,p)
  | _,.rung _ _ t,j+1 => entry t j

theorem last_packed (a : Lane→Bool) (i : Int) (k : Nat) :
    lastCap (packTail a i k)=(a .rightDirect,a .rightOuter) := by
  induction k generalizing i <;> simp_all [lastCap,packTail]

theorem entry_packed (a : Lane→Bool) (i : Int) {j k : Nat} (h : j<k) :
    entry (packTail a i k) j = (a (.across (i+j)),markPort a (i+j)) := by
  induction k generalizing i j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => simp [packTail,entry]
    | succ j =>
      simp only [packTail,entry]
      rw [ih _ (show j<k by omega)]
      rw [show i+1+(j:Int)=i+(j+1:Nat) by omega]

theorem tail_ext {k : Nat} (a b : Tail k) (cap : lastCap a=lastCap b)
    (all : ∀j<k, entry a j=entry b j) : a=b := by
  induction a with
  | endCap c => cases b;exact congrArg Tail.endCap cap
  | @rung n v p t ih =>
    cases b with | rung w q s =>
      have h := all 0 (by omega)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact congrArg (Tail.rung v p) (ih s cap (fun j hj=>all (j+1) (by omega)))

def unpack {ds : List Bool} (v : Diagram ds) : Lane→Bool
  | .leftDirect => v.1.1.1
  | .leftOuter => v.1.1.2
  | .rightDirect => (lastCap v.2).1
  | .rightOuter => (lastCap v.2).2
  | .across c => (entry v.2 (c-2).toNat).1
  | .top c => if c=1 then v.1.2.1 else (entry v.2 (c-2).toNat).2.1
  | .bottom c => if c=1 then v.1.2.2 else (entry v.2 (c-2).toNat).2.2

theorem unpack_pack (ds : List Bool) (a : Lane→Bool) (l : Lane)
    (ok : laneValid (ds.length+3 : Nat) l) : unpack (pack ds a) l = a l := by
  have atc (c : Int) (lo : 2≤c) (hi : c<(ds.length:Int)+2) :
      entry (packTail a 2 ds.length) (c-2).toNat=(a (.across c),markPort a c) := by
    rw [entry_packed a 2 (show (c-2).toNat<ds.length by omega),show 2+((c-2).toNat : Int)=c by omega]
  cases l with
  | leftDirect | leftOuter => rfl
  | rightDirect | rightOuter => simp [unpack,pack,last_packed]
  | across c => simp [laneValid] at ok;simp [unpack,pack,atc c (by omega) (by omega)]
  | top c | bottom c =>
    simp [laneValid] at ok
    by_cases edge : c=1
    · subst c;rfl
    · simp [unpack,pack,edge,atc c (by omega) (by omega),markPort]

theorem pack_unpack {ds : List Bool} (v : Diagram ds) : pack ds (unpack v)=v := by
  rcases v with ⟨⟨c,p⟩,t⟩
  apply Prod.ext
  · rfl
  · apply tail_ext
    · simp [pack,last_packed,unpack]
    · intro j hj
      simp only [pack,entry_packed _ _ hj,markPort,unpack]
      simp [show (2+(j:Int))≠1 by omega,show (2+(j:Int)-2).toNat=j by omega]

theorem pack_eq_of_agree {ds : List Bool} {a b : Lane→Bool}
    (h : ∀l, laneValid (ds.length+3 : Nat) l → a l=b l) : pack ds a=pack ds b := by
  apply Prod.ext
  · simp [pack,markPort,h .leftDirect trivial,h .leftOuter trivial,h (.top 1) (by simp [laneValid];omega),
      h (.bottom 1) (by simp [laneValid];omega)]
  · apply tail_ext
    · simp [pack,last_packed,h .rightDirect trivial,h .rightOuter trivial]
    · intro j hj
      simp only [pack,entry_packed _ _ hj,markPort]
      rw [h (.across _) (by simp [laneValid];omega),h (.top _) (by simp [laneValid];omega),h (.bottom _) (by simp [laneValid];omega)]

end MuThree.Ladder.Axial
