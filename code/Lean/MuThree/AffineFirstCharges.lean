import MuThree.AffineLowWeights

namespace MuThree.Affine.Band

private theorem indicator {x : Shape} (ys : List Shape) (nd : ys.Nodup) (mem : x∈ys) :
    symSum ys (fun a=>delta x a)=1 := by
  classical
  induction ys with
  | nil => simp at mem
  | cons y ys ih =>
    obtain ⟨far,d⟩ := List.nodup_cons.mp nd
    change delta x y+symSum ys _=_
    rcases List.mem_cons.mp mem with e|h
    · subst y
      rw [sym_congr ys (fun v hv=>show delta x v=0 by simp [delta,show x≠v from fun e=>far (e ▸ hv)]),zero_sum]
      simp [delta]
    · rw [ih d h]
      simp [delta,show x≠y from fun e=>far (e ▸ h)]

private theorem sums_add (ys : List α) (f g : α→Nat) :
    symSum ys (fun x=>f x+g x)=symSum ys f+symSum ys g := by
  induction ys with
  | nil => rfl
  | cons y ys ih => change f y+g y+symSum ys _=f y+symSum ys f+(g y+symSum ys g);rw [ih];omega

private theorem all_freq (xs ys : List Shape) (nd : ys.Nodup) (inc : ∀x∈xs,x∈ys) :
    symSum ys (freq xs)=xs.length := by
  classical
  induction xs with
  | nil =>
    rw [sym_congr _ (fun x _=>show freq [] x=0 by simp [freq]),zero_sum];rfl
  | cons x xs ih =>
    have step (v : Shape) : freq (x::xs) v=freq xs v+delta x v := by simp [freq,delta,List.count_cons]
    rw [sym_congr _ (fun v _=>step v),sums_add,indicator ys nd (inc x (by simp)),ih (fun y hy=>inc _ (List.mem_cons_of_mem _ hy))]
    rfl

private theorem freq_zero (xs : List Shape) (u : Shape) (d : u∉xs) : freq xs u=0 := by
  classical
  simpa [freq] using List.count_eq_zero.mpr d

/-- In degrees k,k+1,k+2 only short partitions contribute, by the
highest-weight obstruction. Their contributions count exactly all Young
paths of that length starting at γ and staying within m+1 rows. -/
theorem low_multiplicity (hm : 2≤m) (R : SchurData m K) (L : LowDegreeLaws R) (t : Nat) (small : t≤2) :
    R.mult (triangular m-1+t)=(paths (m+1) (gamma m) t).length := by
  let xs := paths (m+1) (gamma m) t
  let k := triangular m-1
  have start : fits (gamma m) (m+1) := fun r hr=>gamma_fits hm r (by omega)
  have length : area (gamma m) (m+1)=k := by rw [area,gamma_fits hm m (by omega),gamma_area m hm,Nat.add_zero]
  have path (u : Shape) (hu : u∈xs) := path_data (gamma_partition m hm) start hu
  have supported (u : Shape) (hu : u∈xs) : u∈R.parts (k+t) := by
    obtain ⟨p,f,a⟩ := path u hu
    rw [length] at a;exact (R.enumerates _ _).mpr ⟨p,m+1,f,a⟩
  have eq (u : Shape) (hu : u∈R.parts (k+t)) : (if u (2*m+1)=0 then R.endMult u else 0)=freq xs u := by
    obtain ⟨pt,grade⟩ := (R.enumerates _ _).mp hu
    by_cases short : u (m+1)=0
    · have fitsShort := fit_from u pt short
      rw [if_pos (fitsShort _ (by omega))]
      exact short_end_freq hm R L t small u pt fitsShort grade
    · have miss : u∉xs := fun h=>short ((path _ h).2.1 _ (Nat.le_refl _))
      rw [freq_zero _ _ miss]
      split
      · rename_i zero;exact long_end_zero hm R L t small u pt (fit_from u pt zero) short grade
      · rfl
  rw [R.cauchy,sym_congr _ eq,all_freq xs _ (R.parts_nodup _) supported]

/-- Both assertions of Lemma 7D.1. The scalar coefficients in the
statement come from a complete growth-graph calculation and division by
the degree 0, 1 and 2 terms of the invariant series. -/
theorem first_spherical_charges (m : Nat) (hm : 2≤m) (K : Nat→Nat) (R : SchurData m K)
    (L : LowDegreeLaws R) :
    let k := triangular m-1
    (∀j<k,K j=0) ∧ K k=1 ∧ K (k+1)=m-1 ∧ K (k+2)=(m-1)^2 ∧
      ∀h,1≤h → ∃j,k≤j ∧ j≤k+h*m ∧ Windows.factorial m^(2*h)≤m^2*Windows.factorial (h*m)*
        symSum (List.range (h*m+1)) (fun i=>(R.parts i).length)*K j := by
  let k := triangular m-1
  have zero (j : Nat) (hj : j<k) := (below_first hm R j hj).2
  have convolution (t : Nat) : R.mult (k+t)=symSum (List.range (t+1))
      (fun i=>K (k+i)*R.invariant (t-i)) := by
    rw [R.harmonic,sum_ignore _ k t (by intro j hj;simp [zero j hj])]
    exact sym_congr _ (fun j _=>by rw [Nat.add_sub_add_left])
  obtain ⟨c0,c1,c2⟩ := short_paths m hm
  have low0 := (low_multiplicity hm R L 0 (by omega)).trans c0
  have low1 := (low_multiplicity hm R L 1 (by omega)).trans c1
  have low2 := (low_multiplicity hm R L 2 (by omega)).trans c2
  change R.mult (k+0)=1 at low0
  change R.mult (k+1)=m at low1
  change R.mult (k+2)=_ at low2
  rw [convolution] at low0 low1 low2
  simp only [show List.range (0+1)=[0] by rfl,show List.range (1+1)=[0,1] by rfl,show List.range (2+1)=[0,1,2] by rfl,
    symSum,Parabolic.sumBy,Nat.add_zero,Nat.sub_zero,Nat.sub_self,Nat.reduceSub,R.invariant_zero,R.invariant_one,
    R.invariant_two (by omega),Nat.mul_one] at low0 low1 low2
  have sq : (m-1)^2+(m-1) = m*(m-1) := by rw [Nat.pow_two,←Nat.add_one_mul,Nat.sub_add_cancel (by omega)]
  have first : K k=1 := low0
  have second : K (k+1)=m-1 := by omega
  have third : K (k+2)=(m-1)^2 := by omega
  exact ⟨zero,first,second,third,fun h hh=>first_band_bound m h hm hh K R⟩

end MuThree.Affine.Band
