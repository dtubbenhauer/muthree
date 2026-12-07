import MuThree.AffineCasimir
import MuThree.AffineWalkBounds

namespace MuThree.Affine.Mean

def weightSum : List Int → Int
  | [] => 0
  | x::xs => x + weightSum xs

private def energy : List Int → Nat
  | [] => 0
  | x::xs => x.toNat + energy xs

private theorem sum_perm {x y : List Int} (p : x.Perm y) : weightSum x=weightSum y := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [weightSum,ih]
  | swap => simp [weightSum]; omega
  | trans _ _ ih jh => exact ih.trans jh

private theorem energy_perm {x y : List Int} (p : x.Perm y) : energy x=energy y := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [energy,ih]
  | swap => simp [energy]; omega
  | trans _ _ ih jh => exact ih.trans jh

private theorem zero_of_nonpos {w : List Int} (zero : weightSum w=0) (all : ∀ x∈w, x≤0) :
    w=List.replicate w.length 0 := by
  have neg (xs : List Int) (h : ∀ x∈xs, x≤0) : weightSum xs≤0 := by
    induction xs with
    | nil => simp [weightSum]
    | cons x xs ih =>
      have tx := h x (by simp)
      have tl := ih (fun v hv => h _ (List.mem_cons_of_mem _ hv))
      simp [weightSum]; omega
  induction w with
  | nil => rfl
  | cons x xs ih =>
    have lx := all x (by simp)
    have lt := fun (v : Int) (hv : v∈xs) => all _ (List.mem_cons_of_mem _ hv)
    have tl := neg xs lt
    simp only [weightSum] at zero
    have eq : x=0 := by omega
    simpa [List.replicate_succ,eq] using congrArg (List.cons (0:Int)) (ih (by omega) lt)

private theorem positive_negative {w : List Int} (zero : weightSum w=0) (nz : w≠List.replicate w.length 0) :
    ∃ x∈w, 0<x ∧ ∃ y∈w, y<0 := by
  have positive : ∃ x∈w, 0<x := by
    by_cases h : ∃ x∈w, 0<x
    · exact h
    · apply False.elim (nz (zero_of_nonpos zero ?_))
      intro x hx
      by_cases p : 0<x
      · exact False.elim (h ⟨x,hx,p⟩)
      · omega
  obtain ⟨x,hx,hp⟩ := positive
  refine ⟨x,hx,hp,?_⟩
  by_cases neg : ∃ y∈w, y<0
  · exact neg
  · have nn (y : Int) (hy : y∈w) : 0≤y := by
      by_cases n : y<0
      · exact False.elim (neg ⟨y,hy,n⟩)
      · omega
    have ps := List.perm_cons_erase hx
    have s := sum_perm ps
    have nonneg (xs : List Int) (h : ∀ v∈xs, 0≤v) : 0≤weightSum xs := by
      induction xs with
      | nil => simp [weightSum]
      | cons z zs ih =>
        have a := h z (by simp)
        have b := ih (fun v hv => h _ (List.mem_cons_of_mem _ hv))
        simp [weightSum]; omega
    have t := nonneg (w.erase x) (fun y hy => nn _ (List.mem_of_mem_erase hy))
    simp only [weightSum] at s
    omega

/-- Weight zero has maximal multiplicity. The input is the generic
sl₂-string injection towards the origin on any root string, for a
coordinate-swappable character. The balancing argument is proved here. -/
theorem zero_maximal (mult : List Int→Nat) (symmetric : ∀ {x y}, x.Perm y → mult x=mult y)
    (rootInj : ∀ x y rest, y<x → mult (x::y::rest) ≤ mult ((x-1)::(y+1)::rest))
    (w : List Int) (zero : weightSum w=0) : mult w≤mult (List.replicate w.length 0) := by
  generalize e : energy w = k
  induction k using Nat.strongRecOn generalizing w with
  | ind k ih =>
    by_cases done : w=List.replicate w.length 0
    · exact Nat.le_of_eq (congrArg mult done)
    · obtain ⟨x,hx,xpos,y,hy,yneg⟩ := positive_negative zero done
      let rest := (w.erase x).erase y
      have hxy : y∈w.erase x := (List.mem_erase_of_ne (show y≠x by omega)).mpr hy
      have perm : w.Perm (x::y::rest) := (List.perm_cons_erase hx).trans (List.Perm.cons x (List.perm_cons_erase hxy))
      let next := (x-1)::(y+1)::rest
      have len := perm.length_eq
      have lnext : next.length=w.length := by simpa [next] using len.symm
      have sum := sum_perm perm
      simp only [weightSum] at sum
      have az : weightSum next=0 := by dsimp [next,weightSum];omega
      have en := energy_perm perm
      have lt : energy next<k := by simp only [next,energy] at en ⊢; omega
      have b := ih (energy next) lt next az rfl
      rw [lnext] at b
      calc mult w = mult (x::y::rest) := symmetric perm
           _ ≤ mult next := rootInj _ _ _ (by omega)
           _ ≤ _ := b

def pairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun j => (List.range j).map fun i => (i,j)

theorem pair_valid {p : Nat × Nat} {n : Nat} (mem : p∈pairs n) : p.1<p.2 ∧ p.2<n := by
  obtain ⟨j,hj,rest⟩ := List.mem_flatMap.mp mem
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp rest
  exact ⟨List.mem_range.mp hi,List.mem_range.mp hj⟩

def prodBy (xs : List α) (f : α→Nat) : Nat :=
  match xs with | [] => 1 | x::zs => f x*prodBy zs f

def span (p : Nat × Nat) := p.2-p.1

def numerator (m : Nat) (p : Nat × Nat) :=
  span p + (lambdaCoord m p.1-lambdaCoord m p.2).toNat

def interior (m : Nat) (p : Nat × Nat) : Bool := 0<p.1 ∧ p.2<2*m

private theorem interior_count (m : Nat) (hm : 2≤m) :
    (pairs (2*m+1)).countP (interior m) = (m-1)*(2*m-1) := by
  have prefixCount (j : Nat) :
      ((List.range j).map fun i => (i,j)).countP (interior m) = if j<2*m then j-1 else 0 := by
    have aux (k : Nat) : ((List.range k).map fun i => (i,j)).countP (interior m) =
        if j<2*m then k-1 else 0 := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ,List.map_append,List.countP_append,ih]
        simp only [List.map_cons,List.map_nil,List.countP_cons,List.countP_nil,Nat.zero_add,interior]
        by_cases p : j<2*m <;> by_cases z : 0<k <;> simp [p,z] <;> (repeat' split) <;> omega
    exact aux j
  have cutoff (n : Nat) : (pairs (n+1)).countP (interior m) =
      (pairs n).countP (interior m) + (if n<2*m then n-1 else 0) := by
    simp [pairs,List.range_succ,List.countP_append,prefixCount]
  have tri (k : Nat) (hk : k+2≤2*m) :
      2*((pairs (k+2)).countP (interior m))=k*(k+1) := by
    induction k with
    | zero => simp [pairs,List.range_succ,interior]
    | succ k ih =>
      have old := ih (by omega)
      rw [show k+1+2=k+2+1 by omega,cutoff,if_pos (by omega),show k+2-1=k+1 by omega]
      grind
  have inner := tri (2*m-2) (by omega)
  rw [show 2*m-2+2=2*m by omega] at inner
  rw [cutoff,if_neg (by omega),Nat.add_zero]
  have eq : (2*m-2)*(2*m-2+1)=2*((m-1)*(2*m-1)) := by
    let z:=m-1
    have mz : m=z+1 := by unfold z;omega
    rw [mz];simp;grind
  omega

private theorem dimension_lower (m dim : Nat) (hm : 2≤m)
    (dimension : dim * prodBy (pairs (2*m+1)) span = prodBy (pairs (2*m+1)) (numerator m)) :
    2^((m-1)*(2*m-1)) ≤ dim := by
  have term (p : Nat×Nat) (hp : p∈pairs (2*m+1)) :
      (if interior m p then 2 else 1)*span p ≤ numerator m p := by
    have hv := pair_valid hp
    by_cases good : interior m p
    · have h : 0<p.1 ∧ p.2<2*m := by simpa [interior] using good
      have eqn : lambdaCoord m p.1-lambdaCoord m p.2=(span p:Int) := by
        simp [lambdaCoord,span,show p.1≠0 by omega,show p.1≠2*m by omega,show p.2≠0 by omega,show p.2≠2*m by omega]
        omega
      simp [good,numerator,eqn];omega
    · simp [good,numerator]
  have combine (xs : List (Nat×Nat)) (inside : ∀ p∈xs, p∈pairs (2*m+1)) :
      2^(xs.countP (interior m))*prodBy xs span ≤ prodBy xs (numerator m) := by
    induction xs with
    | nil => simp [prodBy]
    | cons p ps ih =>
      have cur := term p (inside p (by simp))
      have tail := ih (fun p h => inside _ (List.mem_cons_of_mem _ h))
      have both := Nat.mul_le_mul cur tail
      cases b : interior m p <;> simp [b,prodBy,Nat.pow_succ] at both ⊢ <;> grind
  have den (xs : List (Nat×Nat)) (inside : ∀ p∈xs, p∈pairs (2*m+1)) : 0<prodBy xs span := by
    induction xs with
    | nil => simp [prodBy]
    | cons p ps ih =>
      have hv := pair_valid (inside p (by simp))
      exact Nat.mul_pos (by unfold span;omega) (ih (fun p h => inside _ (List.mem_cons_of_mem _ h)))
  have lower := combine (pairs (2*m+1)) (fun _ h => h)
  rw [interior_count m hm,←dimension] at lower
  exact Nat.le_of_mul_le_mul_right lower (den _ (fun _ h => h))

private def alphabet (m : Nat) : List Int :=
  (List.range (2*m-1)).map fun k : Nat => (k:Int)-((m:Int)-1)

private def vectors (letters : List Int) : Nat → List (List Int)
  | 0 => [[]]
  | n+1 => letters.flatMap fun x => (vectors letters n).map (x::·)

private theorem vectors_length (letters : List Int) (n : Nat) : (vectors letters n).length=letters.length^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have size (l : List Int) : (l.flatMap fun x => (vectors letters n).map (x::·)).length = l.length*letters.length^n := by
      induction l with
      | nil => simp
      | cons x xs i =>
        simp only [List.flatMap_cons,List.length_cons,List.length_append,List.length_map,ih,i,Nat.add_mul,Nat.one_mul];omega
    simpa [vectors,Nat.pow_succ,Nat.mul_comm] using size letters

private theorem vector_member (letters : List Int) (w : List Int) (h : ∀ x∈w, x∈letters) :
    w∈vectors letters w.length := by
  induction w with
  | nil => simp [vectors]
  | cons x xs ih =>
    exact List.mem_flatMap.mpr ⟨x,h x (by simp),List.mem_map.mpr ⟨xs,ih (fun v hv => h _ (List.mem_cons_of_mem _ hv)),rfl⟩⟩

/-- Representation-theoretic input: character on the standard coordinates
of type A. Weyl dimension, Weyl symmetry, the weight-polytope bound, and
sl₂ root injections are generic facts about the actual character. -/
structure CharacterData (m : Nat) where
  weights : List (List Int)
  nodup : weights.Nodup
  mult : List Int → Nat
  complete : ∀ w, mult w>0 ↔ w∈weights
  rank : ∀ w∈weights, w.length=2*m+1
  trace_zero : ∀ w∈weights, weightSum w=0
  polytope : ∀ w∈weights, ∀ x∈w, -((m:Int)-1)≤x ∧ x≤(m:Int)-1
  symmetry : ∀ {x y}, x.Perm y → mult x=mult y
  root_injection : ∀ x y rest, y<x → mult (x::y::rest) ≤ mult ((x-1)::(y+1)::rest)
  weyl : Parabolic.sumBy weights mult * prodBy (pairs (2*m+1)) span =
    prodBy (pairs (2*m+1)) (numerator m)

def zeroDim (W : CharacterData m) := W.mult (List.replicate (2*m+1) 0)

theorem zero_bound (m : Nat) (hm : 2≤m) (W : CharacterData m) :
    2^((m-1)*(2*m-1)) ≤ (2*m-1)^(2*m+1) * zeroDim W := by
  have supported (w : List Int) (hw : w∈W.weights) : w∈vectors (alphabet m) (2*m+1) := by
    rw [←W.rank w hw]
    apply vector_member
    intro x hx
    have box := W.polytope w hw x hx
    let k := (x+(m:Int)-1).toNat
    exact List.mem_map.mpr ⟨k,List.mem_range.mpr (by dsimp [k];omega),by dsimp [k];omega⟩
  have max (w : List Int) (hw : w∈W.weights) : W.mult w ≤ zeroDim W := by
    have h := zero_maximal W.mult W.symmetry W.root_injection w (W.trace_zero w hw)
    simpa [zeroDim,W.rank w hw] using h
  have size := nodup_subset_length W.nodup supported
  rw [vectors_length] at size
  simp [alphabet] at size
  have upper (l : List (List Int)) (sub : ∀ w∈l, w∈W.weights) :
      Parabolic.sumBy l W.mult ≤ l.length*zeroDim W := by
    induction l with
    | nil => simp [Parabolic.sumBy]
    | cons w xs ih =>
      have h := max w (sub _ (by simp))
      have t := ih (fun v hv => sub v (List.mem_cons_of_mem _ hv))
      simp only [Parabolic.sumBy,List.length_cons,Nat.add_mul,Nat.one_mul];omega
  exact Nat.le_trans (dimension_lower m _ hm W.weyl)
    (Nat.le_trans (upper W.weights (fun _ h => h)) (Nat.mul_le_mul_right _ size))

end MuThree.Affine.Mean
