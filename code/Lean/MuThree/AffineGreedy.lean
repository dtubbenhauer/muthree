import Std

namespace MuThree.Affine

/-! The charge matching argument of §7C. A match (s,t) uses a letter i
in row s and a letter i+1 in row t, with the top row numbered 1. Within a
semistandard row, i lies to the left of i+1. Scanning from right to left
therefore takes the smallest unused t>s, or the smallest unused t on a wrap. -/
abbrev Matches := List (Nat × Nat)

def targetPrefix (r : Nat) : Matches → Nat
  | [] => 0
  | (_, t) :: xs => (if t ≤ r then 1 else 0) + targetPrefix r xs

def sourceBefore (r : Nat) : Matches → Nat
  | [] => 0
  | (s, _) :: xs => (if s < r then 1 else 0) + sourceBefore r xs

def matchDeficit (xs : Matches) (r : Nat) : Int :=
  (targetPrefix r xs : Int) - sourceBefore r xs

def wraps : Matches → Nat
  | [] => 0
  | (s,t) :: xs => (if t ≤ s then 1 else 0) + wraps xs

def greedy : Matches → Prop
  | [] => True
  | (s,t) :: xs =>
    (if s<t then ∀ v ∈ xs, s < v.2 → t ≤ v.2
     else ∀ v ∈ xs, t ≤ v.2 ∧ v.2 ≤ s) ∧ greedy xs

private theorem target_prefix_eq {x y : Nat} {xs : Matches}
    (same : ∀ v ∈ xs, v.2 ≤ x ↔ v.2 ≤ y) :
    targetPrefix x xs = targetPrefix y xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := same a (by simp)
    have tail := ih (fun v hv => same v (List.mem_cons_of_mem _ hv))
    simp [targetPrefix,ha,tail]

private theorem source_monotone {x y : Nat} (h : x ≤ y) (xs : Matches) :
    sourceBefore x xs ≤ sourceBefore y xs := by
  induction xs with
  | nil => simp [sourceBefore]
  | cons v xs ih =>
    simp only [sourceBefore]
    split <;> split <;> omega

private theorem source_le_length (r : Nat) (xs : Matches) : sourceBefore r xs ≤ xs.length := by
  induction xs with
  | nil => simp [sourceBefore]
  | cons v xs ih =>
    simp [sourceBefore]
    split <;> omega

private theorem all_targets_before {r : Nat} {xs : Matches} (le : ∀ v ∈ xs, v.2 ≤ r) :
    targetPrefix r xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    have hd := le v (by simp)
    have tl := ih (fun a h => le a (List.mem_cons_of_mem _ h))
    simp [targetPrefix,hd,tl,Nat.add_comm]

private theorem all_targets_after {r : Nat} {xs : Matches} (lt : ∀ v ∈ xs, r < v.2) :
    targetPrefix r xs = 0 := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    have hd := lt v (by simp)
    have tl := ih (fun a h => lt a (List.mem_cons_of_mem _ h))
    simp [targetPrefix,show ¬ v.2 ≤ r by omega,tl]

theorem matchDeficit_le_wraps (xs : Matches) (r : Nat) :
    matchDeficit xs r ≤ (wraps xs : Int) := by
  induction xs with
  | nil => simp [matchDeficit,sourceBefore,targetPrefix,wraps]
  | cons v xs ih =>
    obtain ⟨s,t⟩ := v
    simp only [matchDeficit,targetPrefix,sourceBefore,wraps,Int.natCast_add] at *
    by_cases a : t≤r <;> by_cases b : s<r <;> by_cases c : t≤s <;> simp [a,b,c] <;> omega

/-- Greedy gives the optimal number of wraps for *any* encounter order
of the i's. Some row cut witnesses that exact number. -/
theorem greedy_wraps_attained (xs : Matches) (hg : greedy xs) :
    ∃ r, matchDeficit xs r = (wraps xs : Int) := by
  induction xs with
  | nil => exact ⟨0, by simp [matchDeficit,targetPrefix,sourceBefore,wraps]⟩
  | cons v xs ih =>
    obtain ⟨s,t⟩ := v
    obtain ⟨choose,tail⟩ := hg
    obtain ⟨r,hr⟩ := ih tail
    have finish (u : Nat) (hu : (wraps ((s,t)::xs) : Int) ≤ matchDeficit ((s,t)::xs) u) :
        ∃ z, matchDeficit ((s,t)::xs) z = (wraps ((s,t)::xs) : Int) :=
      ⟨u, Int.le_antisymm (matchDeficit_le_wraps _ _) hu⟩
    by_cases nowrap : s<t
    · simp only [if_pos nowrap] at choose
      by_cases gap : s<r ∧ r<t
      · have tgt := target_prefix_eq (x:=r) (y:=s) (xs:=xs) (by
          intro v hv
          have q := choose v hv
          omega)
        have src := source_monotone (x:=s) (y:=r) (by omega) xs
        apply finish s
        simp [matchDeficit,wraps,targetPrefix,sourceBefore,show ¬t≤s by omega] at *
        omega
      · apply finish r
        simp only [matchDeficit,wraps,targetPrefix,sourceBefore,Int.natCast_add] at *
        by_cases a : t≤r <;> by_cases b : s<r <;> by_cases c : t≤s <;> simp [a,b,c] <;> omega
    · have wrapped : t≤s := by omega
      simp only [if_neg nowrap] at choose
      have at_s := all_targets_before (xs:=xs) (r:=s) (fun v hv => (choose v hv).2)
      have nonneg := source_le_length s xs
      have at_s_ge (q : matchDeficit xs r ≤ matchDeficit xs s) :
          (wraps ((s,t)::xs) : Int) ≤ matchDeficit ((s,t)::xs) s := by
        simp [matchDeficit,wraps,targetPrefix,sourceBefore,wrapped] at *
        omega
      by_cases small : r<t
      · have tgt := all_targets_after (xs:=xs) (r:=r) (by
          intro v hv
          have := (choose v hv).1
          omega)
        apply finish s
        apply at_s_ge
        simp only [matchDeficit,tgt,at_s]
        omega
      · by_cases large : s<r
        · have tgt := all_targets_before (xs:=xs) (r:=r) (by
            intro v hv
            have := (choose v hv).2
            omega)
          have src := source_monotone (x:=s) (y:=r) (by omega) xs
          apply finish s
          apply at_s_ge
          simp only [matchDeficit,tgt,at_s]
          omega
        · apply finish r
          simp [matchDeficit,wraps,targetPrefix,sourceBefore,wrapped,large,show t≤r by omega] at *
          omega

private theorem list_min {xs : List Nat} (nonempty : xs ≠ []) :
    ∃ x ∈ xs, ∀ v ∈ xs, x ≤ v := by
  cases hm : xs.min? with
  | none => exact False.elim (nonempty (List.min?_eq_none_iff.mp hm))
  | some x =>
    refine ⟨x, ?_⟩
    exact (List.min?_eq_some_iff Nat.le_refl (fun a b => by
      by_cases h : a≤b <;> simp [Nat.min_def,h]) (fun a b c => by omega)).mp hm

private theorem pick_target (s : Nat) {ys : List Nat} (nonempty : ys ≠ []) :
    ∃ t ∈ ys, (if s<t then ∀ v ∈ ys, s<v → t≤v else ∀ v ∈ ys, t≤v ∧ v≤s) := by
  let eligible := ys.filter fun t => s < t
  by_cases empty : eligible = []
  · obtain ⟨t,ht,hmin⟩ := list_min nonempty
    have small (v : Nat) (hv : v ∈ ys) : v ≤ s := by
      by_cases large : s<v
      · have mem : v ∈ eligible := by simp [eligible,hv,large]
        simp [empty] at mem
      · omega
    refine ⟨t,ht,?_⟩
    rw [if_neg (by have := small t ht; omega)]
    exact fun v hv => ⟨hmin v hv,small v hv⟩
  · obtain ⟨t,ht,hmin⟩ := list_min empty
    have elem : t ∈ ys ∧ s<t := by simpa [eligible] using ht
    refine ⟨t,elem.1,?_⟩
    rw [if_pos elem.2]
    exact fun v hv h => hmin v (by simp [eligible,hv,h])

/-- A greedy matching exists for every prescribed encounter order and
multiset of target rows of the same size. -/
theorem greedy_exists (sources targets : List Nat) (same : sources.length = targets.length) :
    ∃ xs : Matches, greedy xs ∧ xs.map Prod.fst = sources ∧ (xs.map Prod.snd).Perm targets := by
  induction sources generalizing targets with
  | nil =>
    have ht : targets=[] := List.length_eq_zero_iff.mp (by simpa using same.symm)
    exact ⟨[],by simp [greedy,ht]⟩
  | cons s ss ih =>
    have n : targets ≠ [] := by intro e; simp [e] at same
    obtain ⟨t,ht,choose⟩ := pick_target s n
    have p := List.perm_cons_erase ht
    obtain ⟨xs,hg,hsrc,htrg⟩ := ih (targets.erase t) (by
      have he := p.length_eq
      simp at same he
      omega)
    have mem (v : Nat × Nat) (hv : v ∈ xs) : v.2 ∈ targets :=
      List.mem_of_mem_erase (htrg.mem_iff.mp (List.mem_map.mpr ⟨v,hv,rfl⟩))
    refine ⟨(s,t)::xs,⟨?_,hg⟩,by simp [hsrc],?_⟩
    · split at choose <;> rename_i h <;> simp only [h,if_true,if_false]
      · exact fun v hv => choose _ (mem v hv)
      · exact fun v hv => choose _ (mem v hv)
    · exact (List.Perm.cons _ htrg).trans p.symm

end MuThree.Affine
