import MuThree.AffinePatterns

namespace MuThree.Affine.Walks

def delta (up : Bool) : Int := if up then 1 else -1

def height : List Bool → Nat → Int
  | [], _ => 0
  | _::_, 0 => 0
  | b::bs, k+1 => delta b + height bs k

theorem height_zero (xs : List Bool) : height xs 0=0 := by cases xs <;> rfl

theorem next_height (xs : List Bool) {k : Nat} (hk : k<xs.length) :
    height xs (k+1)-height xs k=delta xs[k] := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons b bs ih =>
    cases k with
    | zero => simp [height,height_zero]
    | succ k =>
      have h := ih (k:=k) (by simp at hk; omega)
      simp only [height,List.getElem_cons_succ]
      omega

theorem height_injective {xs ys : List Bool} (len : xs.length=ys.length)
    (same : ∀ k≤xs.length, height xs k=height ys k) : xs=ys := by
  apply List.ext_getElem len
  intro i hx hy
  have x := next_height xs hx
  have y := next_height ys hy
  rw [same _ (by omega),same _ (by omega)] at x
  have d : delta xs[i]=delta ys[i] := by omega
  cases a : xs[i] <;> cases b : ys[i] <;> simp_all [delta]

/-- All walks of a given length inside the integer path [-h,h], from a
to b. Recording ± as a Boolean retains the actual rounding choices. -/
def paths (h : Nat) (a b : Int) : Nat → List (List Bool)
  | 0 => if -(h:Int)≤a ∧ a≤h ∧ a=b then [[]] else []
  | n+1 => if -(h:Int)≤a ∧ a≤h then
      (paths h (a+1) b n).map (true::·) ++ (paths h (a-1) b n).map (false::·)
    else []

theorem path_data (h : Nat) (a b : Int) (n : Nat) {xs : List Bool} (mem : xs∈paths h a b n) :
    xs.length=n ∧ a+height xs n=b ∧ ∀ k≤n, -(h:Int)≤a+height xs k ∧ a+height xs k≤h := by
  induction n generalizing a xs with
  | zero =>
    simp only [paths] at mem
    split at mem
    · simp at mem
      subst xs
      simp [height]
      omega
    · simp at mem
  | succ n ih =>
    simp only [paths] at mem
    split at mem
    · rename_i start
      rcases List.mem_append.mp mem with up | down
      · obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp up
        obtain ⟨len,last,steps⟩ := ih (a+1) hys
        refine ⟨by simp [len],by simp [height,delta]; omega,?_⟩
        intro k hk
        cases k with
        | zero => simpa [height] using start
        | succ k =>
          have := steps k (by omega)
          simp [height,delta]; omega
      · obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp down
        obtain ⟨len,last,steps⟩ := ih (a-1) hys
        refine ⟨by simp [len],by simp [height,delta]; omega,?_⟩
        intro k hk
        cases k with
        | zero => simpa [height] using start
        | succ k =>
          have := steps k (by omega)
          simp [height,delta]; omega
    · simp at mem

theorem paths_nodup (h : Nat) (a b : Int) (n : Nat) : (paths h a b n).Nodup := by
  induction n generalizing a with
  | zero => simp only [paths]; split <;> simp
  | succ n ih =>
    simp only [paths]
    split
    · apply List.nodup_append.mpr
      refine ⟨?_,?_,?_⟩
      · apply List.pairwise_map.mpr
        exact (ih _).imp fun ne eq => ne (List.cons.inj eq).2
      · apply List.pairwise_map.mpr
        exact (ih _).imp fun ne eq => ne (List.cons.inj eq).2
      · intro u hu v hv eq
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
        simp at eq
    · simp

/-- The finite path adjacency power as a count of all two possible first
steps, including endpoint conditions. -/
def pathPower (h : Nat) (a b : Int) : Nat → Nat
  | 0 => if -(h:Int)≤a ∧ a≤h ∧ a=b then 1 else 0
  | n+1 => if -(h:Int)≤a ∧ a≤h then pathPower h (a+1) b n + pathPower h (a-1) b n else 0

theorem paths_length (h : Nat) (a b : Int) (n : Nat) :
    (paths h a b n).length=pathPower h a b n := by
  induction n generalizing a with
  | zero => simp only [paths,pathPower]; split <;> rfl
  | succ n ih => simp only [paths,pathPower]; split <;> simp [ih]

theorem positive_even (h k : Nat) (hh : 1≤h) : 0<pathPower h 0 0 (2*k) := by
  induction k with
  | zero => simp [pathPower]
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega]
    simp [pathPower,show (1:Int)≤h by omega,show -(h:Int)≤1 by omega,
      show -(h:Int)≤ -1 by omega,show (-1:Int)≤h by omega]
    omega

/-- One independently chosen closed bounded walk per free even row. Row
k+2 in the half-indexing takes 2k middle steps. The rows are stored last
first, which makes each insertion an ordinary list cons. -/
def families (h : Nat) : Nat → List (List (List Bool))
  | 0 => [[]]
  | k+1 => (paths h 0 0 (2*k)).flatMap fun p => (families h k).map (p::·)

def familySize (h : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => pathPower h 0 0 (2*k)*familySize h k

theorem families_length (h n : Nat) : (families h n).length=familySize h n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [families,familySize]
    rw [←paths_length]
    generalize paths h 0 0 (2*k) = ps
    induction ps with
    | nil => simp
    | cons p ps i => simp [i,ih,Nat.add_mul]; omega

theorem size_pos (h n : Nat) (hh : 1≤h) : 0<familySize h n := by
  induction n with
  | zero => simp [familySize]
  | succ n ih => exact Nat.mul_pos (positive_even h n hh) ih

theorem families_nodup (h n : Nat) : (families h n).Nodup := by
  induction n with
  | zero => simp [families]
  | succ n ih =>
    apply List.pairwise_flatMap.mpr
    refine ⟨?_,?_⟩
    · intro p _
      apply List.pairwise_map.mpr
      exact ih.imp fun ne eq => ne (List.cons.inj eq).2
    · apply (paths_nodup h 0 0 (2*n)).imp
      intro p q ne xs hx ys hy eq
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact ne (List.cons.inj eq).1

theorem rows_length {h n : Nat} {rows : List (List Bool)} (mem : rows∈families h n) :
    rows.length=n := by
  induction n generalizing rows with
  | zero => simpa [families] using congrArg List.length (show rows=[] by simpa [families] using mem)
  | succ n ih =>
    obtain ⟨_,_,hm⟩ := List.mem_flatMap.mp mem
    obtain ⟨ps,hps,rfl⟩ := List.mem_map.mp hm
    simp [ih hps]

theorem row_member {h n : Nat} {rows : List (List Bool)} (mem : rows∈families h n)
    (j : Nat) (hj : j<n) : rows[j]?.getD [] ∈ paths h 0 0 (2*(n-1-j)) := by
  induction n generalizing j rows with
  | zero => omega
  | succ n ih =>
    obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp mem
    obtain ⟨ps,hps,rfl⟩ := List.mem_map.mp hm
    cases j with
    | zero => simpa using hp
    | succ j =>
      have step := ih hps j (by omega)
      simpa [show n-(j+1)=n-1-j by omega] using step

end MuThree.Affine.Walks
