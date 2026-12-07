import MuThree.AffineWindows

/-! §7F, lines 2877–2891. Residues and places are zero-based in this
file, so the correction j−i is the same as in the manuscript. -/
namespace MuThree.Affine.Weight

def z (m i : Nat) : Int :=
  if i=0 then (m:Int)-1
  else if i=2*m then (if m%2=0 then 1-(m:Int) else (m:Int)-1)
  else if m%2=1 ∧ i+1=2*m then 1-(m:Int)
  else (i:Int)-m

def residue (m j : Nat) : Nat :=
  if j=0 then 0
  else if j=2*m then (if m%2=0 then 2*m else 2*m-1)
  else if m%2=1 ∧ j=1 then 2*m
  else 2*m-j

def sortedZ (m j : Nat) : Int :=
  if j=0 then (m:Int)-1 else if j=2*m then 1-(m:Int) else (m:Int)-j

theorem correct_sort (m j : Nat) (hm : 2≤m) (hj : j≤2*m) :
    z m (residue m j)=sortedZ m j := by
  unfold z residue sortedZ
  split <;> split <;> repeat' (first | split | split at *)
  all_goals omega

def coordinate (m p j : Nat) : Int := (p:Int)*z m (residue m j)+(j:Int)-residue m j

theorem difference (m p j : Nat) (hm : 2≤m) (hj : j<2*m) :
    coordinate m p j - coordinate m p (j+1) =
      (p:Int)*(sortedZ m j - sortedZ m (j+1)) + (residue m (j+1):Int)-residue m j-1 := by
  simp only [coordinate,correct_sort _ _ hm (show j≤2*m by omega),
    correct_sort _ _ hm (show j+1≤2*m by omega),Int.mul_sub,Int.natCast_add,Int.cast_ofNat_Int]
  omega

theorem sorted_steps (m j : Nat) (hm : 2≤m) (hj : j<2*m) :
    (sortedZ m j - sortedZ m (j+1)=0 ∧
      1≤(residue m (j+1):Int)-residue m j ∧ (residue m (j+1):Int)-residue m j≤2*m) ∨
    (sortedZ m j - sortedZ m (j+1)=1 ∧
      -(2*(m:Int))≤(residue m (j+1):Int)-residue m j ∧ (residue m (j+1):Int)-residue m j≤ -1) := by
  unfold sortedZ residue
  repeat' split
  all_goals omega

theorem restricted (m p : Nat) (hm : 2≤m) (hp : 2*m+1<p) (j : Nat) (hj : j<2*m) :
    0≤coordinate m p j - coordinate m p (j+1) ∧
      coordinate m p j - coordinate m p (j+1)<p := by
  rw [difference _ _ _ hm hj]
  rcases sorted_steps _ _ hm hj with ⟨e,h⟩|⟨e,h⟩
  · rw [e,Int.mul_zero]; omega
  · rw [e,Int.mul_one]; omega

theorem positive_first_difference (m p : Nat) (hm : 2≤m) :
    0 < coordinate m p 0 - coordinate m p 1 := by
  rw [show 1=0+1 by rfl,difference _ _ _ hm (by omega)]
  simp [sortedZ,residue,show 1≠2*m by omega]
  split <;> omega

/-- Every positive coroot evaluates on the shifted weight strictly between
consecutive multiples of p. Its nonzero residue is the difference of two
distinct positions in the original window. -/
theorem regular (m p j k : Nat) (hm : 2≤m) (hp : 2*m+1<p) (hjk : j<k) (hk : k≤2*m) :
    ¬ (p:Int) ∣ (coordinate m p j - coordinate m p k + ((k:Int)-j)) := by
  have diff : residue m j ≠ residue m k ∧ residue m j ≤ 2*m ∧ residue m k ≤ 2*m := by
    unfold residue
    repeat' split
    all_goals omega
  intro ex
  obtain ⟨q,hq⟩ := ex
  let t := q - (z m (residue m j)-z m (residue m k))
  have eq : (residue m k:Int) - residue m j = (p:Int)*t := by
    unfold coordinate at hq
    dsimp [t]
    rw [Int.mul_sub,Int.mul_sub]
    omega
  by_cases l : t<0
  · have := Int.mul_le_mul_of_nonneg_left (show t≤ -1 by omega) (show 0≤(p:Int) by omega)
    omega
  · by_cases h : t=0
    · rw [h,Int.mul_zero] at eq; omega
    · have := Int.mul_le_mul_of_nonneg_left (show 1≤t by omega) (show 0≤(p:Int) by omega)
      omega


open Windows

private def sortedIndex (m : Nat) (i : Fin (2*m+1)) : Fin (2*m+1) :=
  ⟨residue m i.val,by
    have := i.isLt
    unfold residue
    repeat' split
    all_goals omega⟩

private def unsortNat (m i : Nat) : Nat :=
  if i=0 then 0
  else if i=2*m then (if m%2=0 then 2*m else 1)
  else if m%2=1 ∧ i=2*m-1 then 2*m
  else 2*m-i

private def unsort (m : Nat) (i : Fin (2*m+1)) : Fin (2*m+1) :=
  ⟨unsortNat m i.val,by
    have := i.isLt
    unfold unsortNat
    repeat' split
    all_goals omega⟩

private theorem left_inverse (m : Nat) (hm : 2≤m) (i : Fin (2*m+1)) :
    unsort m (sortedIndex m i)=i := by
  apply Fin.ext
  have := i.isLt
  change unsortNat m (residue m i.val)=i.val
  unfold unsortNat residue
  repeat' split
  all_goals omega

private theorem right_inverse (m : Nat) (hm : 2≤m) (i : Fin (2*m+1)) :
    sortedIndex m (unsort m i)=i := by
  apply Fin.ext
  have := i.isLt
  change residue m (unsortNat m i.val)=i.val
  unfold unsortNat residue
  repeat' split
  all_goals omega

private theorem range_unique (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt h
  have := congrArg Fin.val h
  simp at this
  omega

def sortingPermutation (m : Nat) (hm : 2≤m) : Perm (2*m+1) where
  f := sortedIndex m
  g := unsort m
  gf := left_inverse m hm
  fg := right_inverse m hm
  perm := by
    let xs := List.finRange (2*m+1)
    have nd := range_unique (2*m+1)
    have nf : (xs.map (sortedIndex m)).Nodup := by
      apply List.pairwise_map.mpr
      apply nd.imp
      intro i j ne eq
      exact ne (by simpa [left_inverse _ hm] using congrArg (unsort m) eq)
    apply List.perm_iff_count.mpr
    intro i
    have mem (j : Fin (2*m+1)) : j∈xs := List.mem_ofFn.mpr ⟨j,rfl⟩
    have image : i∈xs.map (sortedIndex m) :=
      List.mem_map.mpr ⟨unsort m i,mem _,right_inverse m hm i⟩
    rw [nf.count,nd.count]
    have hi : i ∈ List.finRange (2*m+1) := mem i
    rw [if_pos image,if_pos hi]

private theorem ordered_eq (m : Nat) (hm : 2≤m) (j : Fin (2*m+1)) :
    sortedZ m j.val = lambda m j := by
  have := j.isLt
  unfold sortedZ lambda
  repeat' split
  all_goals omega

private theorem reversed_lambda (m : Nat) (i : Fin (2*m+1)) :
    lambda m i.rev = -lambda m i := by
  have := i.isLt
  unfold lambda
  rw [Fin.val_rev]
  repeat' split
  all_goals omega

/-- The window of C_m before reversing its columns to obtain u_m. Its
residues are sigma after column reversal, and its winding is lambda. -/
def annularColumn (m : Nat) (hm : 2≤m) : Window (2*m+1) :=
  left ((sortingPermutation m hm).mul (Perm.reverse (2*m+1))) (translation m)

theorem annular_coset (m : Nat) (hm : 2≤m) : inCoset m (annularColumn m hm) := by
  refine ⟨(sortingPermutation m hm).mul (Perm.reverse _),Perm.one _,?_⟩
  apply Window.ext_data <;> intro i <;> rfl

theorem increasing_window (m : Nat) (hm : 2≤m) (j : Fin (2*m+1)) :
    Windows.entry (right (annularColumn m hm) (Perm.reverse _)) j =
      (residue m j.val:Int) + 1 - (2*(m:Int)+1)*z m (residue m j.val) := by
  change ((residue m j.rev.rev.val : Nat):Int)+1+((2*m+1:Nat):Int)*lambda m j.rev=_
  rw [Fin.rev_rev,reversed_lambda,correct_sort _ _ hm (by have := j.isLt; omega),ordered_eq _ hm]
  simp only [Int.natCast_add,Int.natCast_mul,Int.cast_ofNat_Int,Int.mul_neg]
  omega

theorem window_order (m : Nat) (hm : 2≤m) (j : Nat) (hj : j<2*m) :
    (residue m j:Int)+1-(2*(m:Int)+1)*z m (residue m j) <
      (residue m (j+1):Int)+1-(2*(m:Int)+1)*z m (residue m (j+1)) := by
  have s := sorted_steps _ _ hm hj
  rw [correct_sort _ _ hm (by omega),correct_sort _ _ hm (by omega)]
  rcases s with ⟨e,d⟩|⟨e,d⟩
  · have eq : sortedZ m j=sortedZ m (j+1) := by omega
    rw [eq]; omega
  · have eq : sortedZ m j=sortedZ m (j+1)+1 := by omega
    rw [eq,Int.mul_add,Int.mul_one]; omega


def uWindow (m : Nat) (hm : 2≤m) := right (annularColumn m hm) (Perm.reverse _)

/-- Inverse shifted action of t_ν σ on zero, in weight coordinates.
The winding is recorded at the input column, hence equals ν_(σ(j)). -/
def inverseDotZero (m p : Nat) (u : Window (2*m+1)) (j : Fin (2*m+1)) : Int :=
  -(p:Int)*u.winding j + ((m:Int)-(u.residue.f j).val) - ((m:Int)-j.val)

theorem actual_weight (m p : Nat) (hm : 2≤m) (j : Fin (2*m+1)) :
    inverseDotZero m p (uWindow m hm) j = coordinate m p j.val := by
  change -(p:Int)*lambda m j.rev + ((m:Int)-residue m j.rev.rev.val) - ((m:Int)-j.val)=_
  rw [Fin.rev_rev,reversed_lambda,Int.neg_mul_neg]
  unfold coordinate
  rw [correct_sort _ _ hm (by have := j.isLt; omega),ordered_eq _ hm]
  omega

private theorem sum_perm {xs ys : List Int} (h : xs.Perm ys) : xs.sum=ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem root_lattice (m p : Nat) (hm : 2≤m) :
    ((List.finRange (2*m+1)).map (fun i => coordinate m p i.val)).sum = 0 := by
  let xs := List.finRange (2*m+1)
  let s := sortingPermutation m hm
  let value := fun i : Fin (2*m+1) => (i.val:Int)
  have sr : (xs.map (value ∘ s.f)).sum = (xs.map value).sum := by
    simpa [List.map_map,xs] using sum_perm (s.perm.map value)
  have sl : (xs.map (lambda m ∘ (Perm.reverse _).f)).sum = (xs.map (lambda m)).sum := by
    simpa [List.map_map,xs] using sum_perm ((Perm.reverse (2*m+1)).perm.map (lambda m))
  have anti : lambda m ∘ (Perm.reverse (2*m+1)).f = fun i => -lambda m i :=
    funext (reversed_lambda m)
  have neg (v : List (Fin (2*m+1))) :
      (v.map (fun i => -lambda m i)).sum = -(v.map (lambda m)).sum := by
    induction v with
    | nil => simp
    | cons i v ih => simp [ih]; omega
  rw [anti,neg] at sl
  have zero : (xs.map (lambda m)).sum = 0 := by omega
  have lemma (v : List (Fin (2*m+1))) :
      (v.map (fun i => coordinate m p i.val)).sum =
      (p:Int)*(v.map (lambda m)).sum + (v.map value).sum - (v.map (value ∘ s.f)).sum := by
    induction v with
    | nil => simp
    | cons i v ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      unfold coordinate
      rw [correct_sort _ _ hm (by have := i.isLt; omega),ordered_eq _ hm,Int.mul_add]
      change _ = _ + ((i.val:Int)+_) - ((residue m i.val:Int)+_)
      omega
  rw [lemma xs,sr,zero,Int.mul_zero]
  omega

end MuThree.Affine.Weight
