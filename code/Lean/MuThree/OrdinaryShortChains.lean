import MuThree.OrdinaryContinuant

namespace MuThree.Ladder

/-- Contracted ordinary marked chains, including the coherent directed
cycle and the three parallel routes of the theta graph. -/
inductive Marks where
  | cycle
  | theta (top : Bool)
  | ladder (left : Bool) (middle : List Bool) (right : Bool)

def flowers : Marks→Nat
  | .cycle => 1
  | .theta _ => 2
  | .ladder _ w _ => w.length+3

def thetaBits := [false,true].flatMap (fun a=>[false,true].flatMap fun b=>[false,true].map fun c=>[a,b,c])

def scalar : Marks→Nat
  | .cycle => [false,true].length
  | .theta top => thetaBits.countP (fun os=>os.count true=if top then 2 else 1)
  | .ladder l w r => value l w r

theorem all_top_realizes (h : Nat) (hh : 2≤h) : ∃M : Marks, scalar M=h ∧ flowers M=h-1 := by
  by_cases two : h=2
  · exact ⟨.cycle,by subst h;decide,by subst h;decide⟩
  by_cases three : h=3
  · exact ⟨.theta true,by subst h;decide,by subst h;decide⟩
  exact ⟨.ladder true (List.replicate (h-4) true) true,by simp [scalar,all_top];omega,by simp [flowers];omega⟩

def positiveDigits (ds : List Nat) := ∀d∈ds,0<d

private theorem sum_append (u v : List Nat) : (u++v).sum=u.sum+v.sum := by
  induction u with
  | nil => simp
  | cons x xs ih => simp [ih];omega

private theorem last_normalize (ds : List Nat) (pos : positiveDigits ds) (h : 2≤(fraction ds).1) :
    ∃ss b,2≤b ∧ positiveDigits ss ∧ (fraction ds).1=(fraction (ss++[b])).1 ∧ ds.sum=(ss++[b]).sum := by
  rcases List.eq_nil_or_concat ds with empty|⟨ls,b,e⟩
  · subst ds;simp [fraction] at h
  · rw [List.concat_eq_append] at e
    subst ds
    have hb := pos b (by simp)
    have p : positiveDigits ls := fun j hj=>pos j (List.mem_append_left _ hj)
    by_cases big : 2≤b
    · exact ⟨ls,b,big,p,rfl,rfl⟩
    · have one : b=1 := by omega
      subst b
      rcases List.eq_nil_or_concat ls with empty|⟨rest,a,e⟩
      · subst ls;simp [fraction] at h
      · rw [List.concat_eq_append] at e
        subst ls
        have aPos := p a (by simp)
        refine ⟨rest,a+1,by omega,fun v hv=>p v (List.mem_append_left _ hv),?_,?_⟩
        · simpa [List.append_assoc] using congrArg Prod.fst (absorb_last_one a rest)
        · simp [sum_append]

private theorem normalized_chain (ss : List Nat) (b : Nat) (endDigit : 2≤b) (pos : positiveDigits ss) :
    ∃M : Marks, scalar M=(fraction (ss++[b])).1 ∧ flowers M=(ss++[b]).sum-1 := by
  cases ss with
  | nil => simpa [fraction] using all_top_realizes b endDigit
  | cons a ms =>
    by_cases big : 2≤a
    · obtain ⟨w,r,eq,size⟩ := continued_fraction_chain a b ms big endDigit
      exact ⟨.ladder true w r,eq,size⟩
    · have first := pos a (by simp)
      have z : a=1 := by omega
      subst a
      cases ms with
      | nil =>
        obtain ⟨M,eq,sz⟩ := all_top_realizes (b+1) (by omega)
        refine ⟨M,?_,?_⟩
        · simpa [fraction,Nat.add_comm] using eq
        · simp at sz ⊢;omega
      | cons c ks =>
        have cpos := pos c (by simp)
        obtain ⟨w,r,eq,sz⟩ := continued_fraction_chain (c+1) b ks (by omega) endDigit
        refine ⟨.ladder true w r,?_,?_⟩
        · exact eq.trans (denominator_complement c (ks++[b])).1.symm
        · change _+3=_
          simp [sum_append] at sz ⊢;omega

/-- The ordinary-ladder scalar realizes the numerator using the full
continued-fraction digit sum minus one flowers, including initial and
final 1 digits and the one-digit, cycle and theta cases. -/
theorem continuant_realizes (ds : List Nat) (pos : positiveDigits ds) (large : 2≤(fraction ds).1) :
    ∃M : Marks,scalar M=(fraction ds).1 ∧ flowers M=ds.sum-1 := by
  obtain ⟨ss,b,endDigit,ps,num,total⟩ := last_normalize ds pos large
  obtain ⟨M,eq,size⟩ := normalized_chain ss b endDigit ps
  exact ⟨M,eq.trans num.symm,size.trans (congrArg (·-1) total.symm)⟩

theorem fib_floor (ds : List Nat) (pos : positiveDigits ds) :
    fib (ds.length+1)≤(fraction ds).1 ∧ fib ds.length≤(fraction ds).2 := by
  induction ds with
  | nil => decide
  | cons a ds ih =>
    obtain ⟨x,y⟩ := ih (fun d hd=>pos d (List.mem_cons_of_mem _ hd))
    have ap := pos a (by simp)
    have u := Nat.le_mul_of_pos_left (fraction ds).1 ap
    simp only [List.length_cons,fib,fraction];omega

private theorem pow_le_fibonacci (j : Nat) : 2^(j/2)≤fib (j+1) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases tiny : j<2
    · rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> decide
    · let k := j-2
      have prev := ih k (by dsimp [k];omega)
      have mono := fib_mono (k+1)
      change fib (k+1)≤fib (k+2) at mono
      have fj : fib (j+1)=fib (k+1)+fib (k+2) := by rw [show j+1=k+1+2 by dsimp [k];omega,fib]
      rw [fj,show j/2=k/2+1 by dsimp [k];omega,Nat.pow_succ];omega

theorem bounded_digit_sum (ds : List Nat) (pos : positiveDigits ds) (bound : ∀d∈ds,d≤B)
    (h : Nat) (num : (fraction ds).1=h) (large : 2≤h) : ds.sum≤B*(2*h.log2+1) := by
  have le := Nat.le_trans (pow_le_fibonacci ds.length) (fib_floor ds pos).1
  rw [num] at le
  have lt := (Nat.le_log2 (by omega : h≠0)).mpr le
  have length : ds.length≤2*h.log2+1 := by omega
  have sum (l : List Nat) (inc : ∀d∈l,d≤B) : l.sum≤B*l.length := by
    induction l with
    | nil => simp
    | cons x xs ih => have c := inc x (by simp);have tail := ih (fun v hv=>inc _ (List.mem_cons_of_mem _ hv))
                      simp [Nat.mul_add];omega
  exact Nat.le_trans (sum ds bound) (Nat.mul_le_mul_left B length)

/-- Aistleitner--Borda--Hauke's digit estimate in integral logarithms, for
reciprocals of reduced fractions of prescribed denominator. -/
def ABHDigits : Prop := ∃C H : Nat,∀h≥H,2≤h → ∃ds,positiveDigits ds ∧ (fraction ds).1=h ∧
  ds.sum≤C*(h.log2+1)*((h.log2+1).log2+1)

theorem short_from_ABH (abh : ABHDigits) : ∃C H : Nat,∀h≥H,2≤h → ∃M : Marks,
    scalar M=h ∧ flowers M≤C*(h.log2+1)*((h.log2+1).log2+1) := by
  obtain ⟨C,H,allRanks⟩ := abh
  refine ⟨C,H,?_⟩
  intro h hh large
  obtain ⟨ds,positive,num,cap⟩ := allRanks h hh large
  obtain ⟨M,val,len⟩ := continuant_realizes ds positive (num ▸ large)
  exact ⟨M,val.trans num,by omega⟩

/-- Uniform bounded partial quotients convert to the promised log-size
marked-chain scalar on precisely the same set of prime denominators. -/
theorem short_from_bounded (S : Nat→Prop) (B : Nat)
    (digits : ∀p,S p → ∃ds,positiveDigits ds ∧ (fraction ds).1=p ∧ ∀d∈ds,d≤B) :
    ∀p,2≤p → S p → ∃M : Marks, scalar M=p ∧ flowers M≤B*(2*p.log2+1) := by
  intro p hp inside
  obtain ⟨ds,positive,num,cap⟩ := digits p inside
  obtain ⟨M,val,len⟩ := continuant_realizes ds positive (num ▸ hp)
  have bound := bounded_digit_sum ds positive cap p num hp
  exact ⟨M,val.trans num,by omega⟩

end MuThree.Ladder
