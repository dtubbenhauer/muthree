import MuThree.AffineWindows

namespace MuThree.Affine.Band

abbrev Ordering (n : Nat) := Fin n → Fin n

def skipIndex (a : Fin (n+1)) (i : Fin n) : Fin (n+1) :=
  ⟨if i.val<a.val then i.val else i.val+1,by split <;> omega⟩

private theorem skipIndex_not (a : Fin (n+1)) (i : Fin n) : skipIndex a i≠a := by
  intro h;have e := congrArg Fin.val h;simp only [skipIndex] at e;split at e <;> omega

private theorem skipIndex_inj (a : Fin (n+1)) {i j : Fin n} (eq : skipIndex a i=skipIndex a j) : i=j := by
  have e := congrArg Fin.val eq
  apply Fin.ext
  by_cases h : i.val<a.val <;> by_cases t : j.val<a.val <;> simp [skipIndex,h,t] at e <;> omega

def extend (a : Fin (n+1)) (f : Ordering n) : Ordering (n+1) :=
  Fin.cases a (fun j=>skipIndex a (f j))

def orders : (n : Nat) → List (Ordering n)
  | 0 => [Fin.elim0]
  | n+1 => (List.finRange (n+1)).flatMap (fun a=>(orders n).map (extend a))

theorem flat_uniform (xs : List α) (f : α→List β) (s : Nat) (uniform : ∀x∈xs,(f x).length=s) :
    (xs.flatMap f).length=xs.length*s := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [uniform x (by simp),ih (fun x h=>uniform x (List.mem_cons_of_mem _ h)),Nat.add_mul];omega

theorem flat_unique (xs : List α) (ys : List β) (f : α→β→γ) (hX : xs.Nodup) (hY : ys.Nodup)
    (inj : ∀{a b x y},f a x=f b y→a=b ∧ x=y) :
    (xs.flatMap (fun x=>ys.map (f x))).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ⟨out,tail⟩ := List.nodup_cons.mp hX
    apply List.nodup_append.mpr
    refine ⟨List.pairwise_map.mpr (hY.imp (fun ne eq=>ne (inj eq).2)),ih tail,?_⟩
    intro a ha b hb eq
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp hb
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
    exact out ((inj eq).1 ▸ hv)

theorem orders_length (n : Nat) : (orders n).length=Windows.factorial n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [orders,flat_uniform _ _ (Windows.factorial n) (by intro a _;simp [ih]),List.length_finRange]
    rfl

theorem orders_nodup (n : Nat) : (orders n).Nodup := by
  induction n with
  | zero => simp [orders]
  | succ n ih =>
    apply flat_unique _ _ _ (by apply List.pairwise_iff_getElem.mpr; intro i j hi hj lt eq; have e := congrArg Fin.val eq; simp at e; omega) ih
    intro a b x y h
    have z := congrFun h 0
    change a=b at z
    subst b
    exact ⟨rfl,funext fun k=>skipIndex_inj a (congrFun h k.succ)⟩

theorem order_injective {p : Ordering n} (mem : p∈orders n) {i j : Fin n} (eq : p i=p j) : i=j := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨a,_,h⟩ := List.mem_flatMap.mp mem
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact False.elim (skipIndex_not a _ eq.symm)
    | succ i =>
      cases j using Fin.cases with
      | zero => exact False.elim (skipIndex_not a _ eq)
      | succ j => exact congrArg Fin.succ (ih hf (skipIndex_inj a eq))

def middleOrders (m : Nat) : Nat→List (List (Ordering m))
  | 0 => [[]]
  | h+1 => (orders m).flatMap (fun p=>(middleOrders m h).map (List.cons p))

theorem middle_size (m h : Nat) : (middleOrders m h).length=Windows.factorial m^h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [middleOrders,flat_uniform _ _ (Windows.factorial m^h) (by intro a _;simp [ih]),orders_length,Nat.pow_succ,Nat.mul_comm]

theorem middle_nodup (m h : Nat) : (middleOrders m h).Nodup := by
  induction h with
  | zero => simp [middleOrders]
  | succ h ih => exact flat_unique _ _ _ (orders_nodup _) ih (fun eq=>List.cons.inj eq)

theorem middle_data {xs : List (Ordering m)} (mem : xs∈middleOrders m h) :
    xs.length=h ∧ ∀p∈xs,p∈orders m := by
  induction h generalizing xs with
  | zero =>
    have : xs=[] := by simpa [middleOrders] using mem
    simp [this]
  | succ h ih =>
    obtain ⟨p,hp,rest⟩ := List.mem_flatMap.mp mem
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp rest
    obtain ⟨e,a⟩ := ih hy
    simp [e,hp];exact a

end MuThree.Affine.Band
