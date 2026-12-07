import MuThree.AffineSchur
import MuThree.AffineKostantSums

namespace MuThree.Affine.Band

open Kostant

private theorem cauchy_schur (xs : List α) (a b : α→Nat) :
    (symSum xs (fun i=>a i*b i))^2 ≤ symSum xs (fun i=>a i*a i)*symSum xs (fun i=>b i*b i) := by
  let f := fun i=>(a i:Int)
  let g := fun i=>(b i:Int)
  let S := total xs (fun i=>f i*g i)
  let A := total xs (fun i=>f i*f i)
  let B := total xs (fun i=>g i*g i)
  have term (i j) : 2*(f i*g i)*(f j*g j)≤(f i*f i)*(g j*g j)+(g i*g i)*(f j*f j) := by
    have eq : (f i*g j-f j*g i)*(f i*g j-f j*g i)=
        (f i*f i)*(g j*g j)+(g i*g i)*(f j*f j)-2*(f i*g i)*(f j*g j) := by grind
    have square (v : Int) : 0≤v*v := by
      by_cases p : 0≤v
      · exact Int.mul_nonneg p p
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have nonneg := square (f i*g j-f j*g i)
    omega
  have row (i) : (2*(f i*g i))*S ≤ (f i*f i)*B+(g i*g i)*A := by
    have v := total_mono xs _ _ (fun j _=>term i j)
    rw [total_mul,total_add,total_mul,total_mul] at v
    exact v
  have factor (u : α→Int) (z : Int) : total xs (fun i=>u i*z)=z*total xs u := by
    rw [total_congr _ (fun i _=>Int.mul_comm (u i) z),total_mul]
  have v := total_mono xs _ _ (fun i _=>row i)
  rw [factor,total_mul,total_add,factor,factor] at v
  change S*(2*S)≤B*A+A*B at v
  have reduced : S*S≤A*B := by
    rw [Int.mul_comm B A] at v
    have e : S*(2*S)=2*(S*S) := by grind
    omega
  have cv (u v : α→Nat) : total xs (fun i=>(u i:Int)*v i)=(symSum xs (fun i=>u i*v i):Int) := by
    simpa [symSum] using total_nat xs (fun i=>u i*v i)
  dsimp [S,A,B,f,g] at reduced
  rw [cv,cv,cv] at reduced
  rw [Nat.pow_two];exact_mod_cast reduced

private theorem sums_map (xs : List α) (f : α→β) (g : β→Nat) :
    symSum (xs.map f) g=symSum xs (fun x=>g (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => change g (f x)+symSum (xs.map f) g=g (f x)+symSum xs _;rw [ih]

private theorem sums_append (xs ys : List α) (f : α→Nat) :
    symSum (xs++ys) f=symSum xs f+symSum ys f := by
  induction xs with
  | nil => change symSum ys f=0+_;omega
  | cons x xs ih => change f x+symSum (xs++ys) f=f x+symSum xs f+_;rw [ih];omega

private theorem sums_mul (xs : List α) (c : Nat) (f : α→Nat) :
    symSum xs (fun i=>c*f i)=c*symSum xs f := by
  induction xs with
  | nil => change 0=c*0;simp
  | cons x xs ih => change c*f x+symSum xs _=c*(f x+symSum xs f);rw [ih,Nat.mul_add]

private theorem reverse_sum (f : Nat→Nat) (t : Nat) :
    symSum (List.range (t+1)) (fun j=>f (t-j))=symSum (List.range (t+1)) f := by
  induction t with
  | zero => rfl
  | succ t ih =>
    conv => lhs; rw [List.range_succ_eq_map]
    change f (t+1)+symSum ((List.range (t+1)).map Nat.succ) (fun j=>f (t+1-j))=_
    rw [sums_map]
    simp only [Nat.succ_sub_succ_eq_sub,ih]
    conv => rhs; rw [List.range_succ,sums_append]
    change _=_+(f (t+1)+0);omega

theorem sum_ignore (f : Nat→Nat) (k t : Nat) (low : ∀j<k,f j=0) :
    symSum (List.range (k+t+1)) f=symSum (List.range (t+1)) (fun j=>f (k+j)) := by
  have s1 : List.range (k+t+1)=List.range k ++ (List.range (t+1)).map (fun j=>k+j) := by
    rw [show k+t+1=k+(t+1) by omega,List.range_add]
  rw [s1,sums_append,sums_map,sym_congr (List.range k) (fun j hj=>low _ (List.mem_range.mp hj)),zero_sum,Nat.zero_add]

theorem band_harmonic_peak (hm : 2≤m) (R : SchurData m K) (t : Nat) :
    ∃ j, triangular m-1≤j ∧ j≤triangular m-1+t ∧
      R.mult (triangular m-1+t) ≤ K j*symSum (List.range (t+1)) (fun i=>(R.parts i).length) := by
  let k := triangular m-1
  obtain ⟨d,le,high⟩ := Walks.maximum_to (fun x=>K (k+x)) t
  refine ⟨k+d,by omega,by omega,?_⟩
  rw [R.harmonic,sum_ignore (fun j=>K j*R.invariant (k+t-j)) k t (by intro j small;simp [(below_first hm R j small).2])]
  have upper := sym_mono (List.range (t+1))
    (f:=fun z=>K (k+z)*R.invariant (k+t-(k+z))) (g:=fun z=>K (k+d)*(R.parts (t-z)).length)
    (by intro z hz;dsimp;rw [Nat.add_sub_add_left]; exact Nat.mul_le_mul (high _ (by have := List.mem_range.mp hz;omega)) (R.invariant_bound _))
  rw [sums_mul,reverse_sum (fun i=>(R.parts i).length) t] at upper
  exact upper

/-- The uniform lower bound of Lemma 7D.1, in integral cross-multiplied
form. Every construction of a family of skew tableaux and every averaging
or convolution estimate is proved here. -/
theorem first_band_bound (m h : Nat) (hm : 2≤m) (hh : 1≤h) (K : Nat→Nat) (R : SchurData m K) :
    ∃j, triangular m-1≤j ∧ j≤triangular m-1+h*m ∧
      Windows.factorial m^(2*h) ≤ m^2*Windows.factorial (h*m)*
        symSum (List.range (h*m+1)) (fun i=>(R.parts i).length)*K j := by
  let k := triangular m-1
  let t := h*m
  let u := bandOuter m h
  have part := outer_partition m h hm
  have short : fits u (m+1) := by intro r hr;simp [u,bandOuter,show ¬r<m by omega]
  have size := band_size hm h
  have target := end_square hm R u part short size
  obtain ⟨j,lj,hj,upper⟩ := band_harmonic_peak hm R t
  refine ⟨j,lj,hj,?_⟩
  obtain ⟨ts,_,full,weight⟩ := R.band_standard_character m h hm hh
  obtain ⟨given,unique,legal⟩ := band_count m h hm hh
  have lower := nodup_subset_length unique (fun T hT=>(full _).mpr (legal T hT))
  have schur := cauchy_schur (R.parts t) (fun p=>R.lr (gamma m) p u) R.standardDegree
  change ts.length=symSum (R.parts t) (fun p=>R.lr (gamma m) p u*R.standardDegree p) at weight
  rw [←target,R.regular_decomp,←weight] at schur
  have occurs := sum_has (R.parts (k+t)) (fun z=>if z (2*m+1)=0 then R.endMult z else 0) u ((R.enumerates _ _).mpr ⟨part,size⟩)
  rw [←R.cauchy] at occurs
  change (if u (2*m+1)=0 then R.endMult u else 0)≤_ at occurs
  rw [if_pos (short _ (by omega))] at occurs
  have sq := Nat.pow_le_pow_left (Nat.mul_le_mul_left m lower) 2
  rw [given,←Nat.pow_mul,Nat.mul_pow] at sq
  have pushed := Nat.mul_le_mul_left (m^2) schur
  have final := Nat.mul_le_mul_left (m^2) (Nat.mul_le_mul_right (Windows.factorial t) (Nat.le_trans occurs upper))
  exact Nat.le_trans (by simpa [Nat.mul_comm h 2] using sq) (Nat.le_trans pushed
    (by simpa [t,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using final))

end MuThree.Affine.Band
