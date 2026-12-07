import MuThree.AffineMean

namespace MuThree.Affine.Kostant

def total (xs : List α) (f : α→Int) : Int :=
  match xs with | [] => 0 | x::xs => f x+total xs f

theorem total_add (xs : List α) (f g : α→Int) :
    total xs (fun x=>f x+g x)=total xs f+total xs g := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [total,ih];omega

theorem total_mul (xs : List α) (c : Int) (f : α→Int) :
    total xs (fun x=>c*f x)=c*total xs f := by
  induction xs with
  | nil => simp [total]
  | cons _ _ ih => simp [total,ih,Int.mul_add]

theorem total_congr (xs : List α) {f g : α→Int} (h : ∀ a∈xs, f a=g a) : total xs f=total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [total,h x (by simp),ih (fun v hv => h _ (List.mem_cons_of_mem _ hv))]

theorem total_zero (xs : List α) : total xs (fun _=>0)=0 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [total,ih]

theorem total_map (xs : List α) (f : α→β) (g : β→Int) : total (xs.map f) g=total xs (fun x=>g (f x)) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [total,ih]

theorem total_swap (xs : List α) (ys : List β) (f : α→β→Int) :
    total xs (fun x=>total ys (f x))=total ys (fun y=>total xs (fun x=>f x y)) := by
  induction xs with
  | nil => simp [total,total_zero]
  | cons x xs ih => simp [total,ih,total_add]

theorem total_nat (xs : List α) (f : α→Nat) : total xs (fun x=>(f x:Int))=(Parabolic.sumBy xs f:Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total,Parabolic.sumBy,ih]

theorem total_const (xs : List α) (c : Int) : total xs (fun _=>c)=(xs.length:Int)*c := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total,ih];grind

theorem fin_single {n : Nat} (k : Fin n) (v : Int) :
    total (List.finRange n) (fun i=>if i=k then v else 0)=v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    cases k using Fin.cases with
    | zero =>
      have nz (k : Fin n) : k.succ ≠ 0 := by intro e; have h := congrArg Fin.val e; simp at h
      simp [List.finRange_succ,total,total_map,nz,total_zero]
    | succ k =>
      have nz : (0:Fin (n+1)) ≠ k.succ := by intro e; have h := congrArg Fin.val e; simp at h
      simp [List.finRange_succ,total,total_map,ih,nz]

abbrev index (m : Nat) := Fin (Mean.pairs (2*m+1)).length
abbrev counts (m : Nat) := index m → Nat
abbrev weight (m : Nat) := Fin (2*m+1) → Int

def root (m : Nat) (k : index m) (i : Fin (2*m+1)) : Int :=
  let p := (Mean.pairs (2*m+1))[k.val]
  (if i.val=p.1 then 1 else 0) - (if i.val=p.2 then 1 else 0)

def content (m : Nat) (x : counts m) : weight m :=
  fun i => total (List.finRange _) (fun k => (x k:Int)*root m k i)

def degree (m : Nat) (x : counts m) : Nat := Parabolic.sumBy (List.finRange _) x

def addRoot (x : counts m) (k : index m) (j : Nat) : counts m :=
  fun t => x t + (if t=k then j else 0)

def subtractRoot (x : counts m) (k : index m) (j : Nat) : counts m :=
  fun t => x t - (if t=k then j else 0)

theorem content_add (m : Nat) (x : counts m) (k : index m) (j : Nat) (i : Fin (2*m+1)) :
    content m (addRoot x k j) i=content m x i + (j:Int)*root m k i := by
  unfold content
  have eq (t : index m) : (addRoot x k j t : Int)*root m t i =
      (x t:Int)*root m t i + (if t=k then (j:Int)*root m k i else 0) := by
    by_cases h : t=k <;> simp [h,addRoot,Int.add_mul]
  rw [total_congr _ (fun t _ => eq t),total_add,fin_single]

/-- Exact ordinary Kostant partition function. The list for a weight
contains every nonnegative tuple of positive-root multiplicities with
that sum exactly once. This definition is independent of λ. -/
structure Partitions (m : Nat) where
  parts : weight m → List (counts m)
  distinct : ∀ z, (parts z).Nodup
  complete : ∀ z x, x∈parts z ↔ content m x=z

/-- Removing j copies of root k is a genuine bijection, giving the key
coefficient identity in differentiation of the Kostant product. -/
theorem delete_root (m : Nat) (P : Partitions m) (z : weight m) (k : index m) (j : Nat) :
    (P.parts (fun i => z i - (j:Int)*root m k i)).length =
      (P.parts z).countP (fun x => j≤x k) := by
  let shifted := P.parts (fun i => z i - (j:Int)*root m k i)
  let original := (P.parts z).filter fun x => j≤x k
  let add := fun x : counts m => addRoot x k j
  have assoc (x : counts m) : x∈shifted ↔ add x∈original := by
    simp only [shifted,original,List.mem_filter,P.complete,decide_eq_true_eq,funext_iff]
    constructor
    · intro eq
      refine ⟨fun i => ?_,by simp [add,addRoot]⟩
      change content m (addRoot x k j) i=z i
      rw [content_add,eq]
      omega
    · intro ⟨eq,_⟩ i
      have pos := eq i
      change content m (addRoot x k j) i=z i at pos
      rw [content_add] at pos
      omega
  have distinct : (shifted.map add).Nodup := by
    apply List.pairwise_map.mpr
    apply (P.distinct _).imp
    intro x y ne h
    apply ne; funext t
    have e := congrFun h t
    simpa [add,addRoot] using e
  have sub : ∀ a∈shifted.map add, a∈original := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact (assoc x).mp hx
  have rev : ∀ a∈original, a∈shifted.map add := by
    intro a ha
    have bound := (List.mem_filter.mp ha).2
    have cap : j≤a k := by simpa using bound
    let x := subtractRoot a k j
    have eq : add x=a := by
      funext t
      by_cases h : t=k
      · subst t; simp [x,add,subtractRoot,addRoot,Nat.sub_add_cancel cap]
      · simp [x,add,subtractRoot,addRoot,h]
    exact List.mem_map.mpr ⟨x,(assoc x).mpr (eq ▸ ha),eq⟩
  have a := nodup_subset_length distinct sub
  have b := nodup_subset_length (List.filter_sublist.nodup (P.distinct z)) rev
  rw [List.countP_eq_length_filter]
  change shifted.length=original.length
  simp only [List.length_map] at a b
  exact Nat.le_antisymm a b

def rho (m : Nat) (i : Fin (2*m+1)) : Int := (m:Int)-i.val

def offset (m : Nat) (p : Windows.Perm (2*m+1)) (u : weight m) : weight m :=
  fun i => Windows.lambda m (p.g i) + rho m (p.g i) - rho m i - u i

def sign (m : Nat) (p : Windows.Perm (2*m+1)) : Int :=
  if ((List.finRange (2*m+1)).flatMap fun i => (List.finRange (2*m+1)).map fun j => (i,j)).countP
      (fun t => t.1.val<t.2.val ∧ (p.f t.2).val<(p.f t.1).val) % 2 = 0 then 1 else -1

/-- The ordinary alternating Weyl--Kostant multiplicity formula and its
standard t-partition analogue for the zero-weight Kostka polynomial.
The graded formula counts partitions by their number of positive roots,
before any differentiation, root-string estimate, or moment calculation. -/
structure Formulas (m : Nat) (W : Mean.CharacterData m) (kostka : Nat→Nat) where
  P : Partitions m
  weyl : List (Windows.Perm (2*m+1))
  distinct : weyl.Nodup
  complete : ∀ p, p∈weyl
  multiplicity : ∀ u : weight m,
    (W.mult ((List.finRange _).map u) : Int) =
      total weyl (fun p=>sign m p*(P.parts (offset m p u)).length)
  graded : ∀ j : Nat, (kostka j:Int) =
      total weyl (fun p=>sign m p*((P.parts (offset m p (fun _=>0))).countP (fun x => degree m x=j)))

theorem shifted_mult (m : Nat) (W : Mean.CharacterData m) (kostka : Nat→Nat) (F : Formulas m W kostka)
    (k : index m) (j : Nat) :
    (W.mult (Mean.rootWeight (2*m+1) (Mean.pairs (2*m+1))[k.val] j):Int) =
      total F.weyl (fun p=>sign m p*((F.P.parts (offset m p (fun _=>0))).countP (fun x => j≤x k))) := by
  let u : weight m := fun i => (j:Int)*root m k i
  have e : Mean.rootWeight (2*m+1) (Mean.pairs (2*m+1))[k.val] j=(List.finRange _).map u := by
    unfold Mean.rootWeight
    apply List.map_congr_left
    intro i _
    simp only [u,root]
    repeat' split <;> grind
  rw [e,F.multiplicity]
  apply total_congr
  intro p _
  have id : offset m p u=(fun i => offset m p (fun _=>0) i-(j:Int)*root m k i) := by
    funext i; simp [offset,u]
  rw [id,delete_root]

end MuThree.Affine.Kostant
