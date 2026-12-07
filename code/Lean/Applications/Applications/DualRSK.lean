import MuThree.FlagLabelsTableaux
import Mathlib.Tactic

/-! The weak row-insertion and diagonal standardization step of Lemma 4B.1.
For a word of distinct values, block labels arriving in decreasing numerical
order are inserted by weak bumping after taking the block quotient. -/
namespace MuThree.Application.DualRSK
open WebMu.Revised.RSKBumping

def weakRow (x : ℕ) : List ℕ → List ℕ × Option ℕ
  | [] => ([x],none)
  | y::ys => if x≤y then (x::ys,some y) else
      let r:=weakRow x ys; (y::r.1,r.2)
def weakInsert (x : ℕ) : List (List ℕ) → List (List ℕ) × ℕ
  | [] => ([[x]],0)
  | r::rs =>
    let s:=weakRow x r
    match s.2 with
    | none => (s.1::rs,0)
    | some y => let t:=weakInsert y rs; (s.1::t.1,t.2+1)
def weakRun : List ℕ → List (List ℕ) → List (List ℕ)
  | [],T => T
  | a::as,T => weakRun as (weakInsert a T).1

def fresh (π : ℕ→ℕ) (x : ℕ) (row : List ℕ) := ∀y∈row, π x=π y → x<y
def before (π : ℕ→ℕ) (r s : List ℕ) := ∀a∈r, fresh π a s
def rows (π : ℕ→ℕ) : List (List ℕ) → Prop
  | [] => True
  | r::rs => r.Pairwise (fun a b=>π a<π b) ∧ before π r rs.flatten ∧ rows π rs

private theorem row_perm (x : ℕ) (r : List ℕ) :
    ((rowInsert x r).1 ++ (rowInsert x r).2.toList).Perm (x::r) := by
  induction r with
  | nil => simp [rowInsert]
  | cons y ys ih =>
    by_cases h : x<y
    · simp only [rowInsert,if_pos h,Option.toList_some]
      exact (List.perm_append_comm (l₁:=ys) (l₂:=[y])).cons x
    · simp only [rowInsert,if_neg h,List.cons_append]
      exact (ih.cons y).trans (List.Perm.swap _ _ _)

private theorem bump_mem (x : ℕ) (r : List ℕ) {y : ℕ}
    (h : (rowInsert x r).2=some y) : y∈r := by
  induction r with
  | nil => simp [rowInsert] at h
  | cons a r ih =>
    by_cases lt : x<a
    · simp [rowInsert,lt] at h; simp [h]
    · exact List.mem_cons_of_mem _ (ih (by simpa [rowInsert,lt] using h))

private theorem out_mem (x : ℕ) (r : List ℕ) {y : ℕ}
    (h : y∈(rowInsert x r).1) : y=x ∨ y∈r :=
  List.mem_cons.mp ((row_perm x r).mem_iff.mp (List.mem_append_left _ h))

private theorem row_data {π : ℕ→ℕ} (mono : Monotone π) (x : ℕ) (r : List ℕ)
    (freshness : fresh π x r) (sorted : r.Pairwise (fun a b=>π a<π b)) :
    (rowInsert x r).1.Pairwise (fun a b=>π a<π b) ∧
    (∀y,(rowInsert x r).2=some y →
      ∀a∈(rowInsert x r).1, π a=π y → a<y) ∧
    weakRow (π x) (r.map π) = ((rowInsert x r).1.map π,(rowInsert x r).2.map π) := by
  induction r with
  | nil => simp [rowInsert,weakRow]
  | cons y r ih =>
    obtain ⟨ltAll,tail⟩ := List.pairwise_cons.mp sorted
    have tailFresh : fresh π x r := fun a ha => freshness a (by simp [ha])
    have compare : x<y ↔ π x≤π y := by
      constructor
      · intro h; exact mono h.le
      · intro h
        by_contra! opp
        exact (Nat.not_lt_of_le opp) (freshness y (by simp) (le_antisymm h (mono opp)))
    by_cases small : x<y
    · have cmp := compare.mp small
      simp only [rowInsert,if_pos small,List.map_cons,weakRow,if_pos cmp,Option.map_some,and_true]
      refine ⟨List.pairwise_cons.mpr ⟨fun a ha=>lt_of_le_of_lt cmp (ltAll a ha),tail⟩,?_⟩
      intro k eqn
      obtain rfl := Option.some.inj eqn
      intro a ha same
      rcases List.mem_cons.mp ha with rfl|ha
      · exact small
      · have := ltAll a ha; omega
    · have cmp : ¬π x≤π y := fun le=>small (compare.mpr le)
      obtain ⟨out,bump,weak⟩ := ih tailFresh tail
      simp only [rowInsert,if_neg small,List.map_cons,weakRow,if_neg cmp,weak]
      refine ⟨List.pairwise_cons.mpr ⟨?_,out⟩,?_,trivial⟩
      · intro a ha
        rcases out_mem x r ha with rfl|h
        · omega
        · exact ltAll _ h
      · intro k h
        have bnd := bump k h
        intro a ha eqn
        rcases List.mem_cons.mp ha with rfl|hh
        · have := ltAll k (bump_mem x r h); omega
        · exact bnd a hh eqn

private theorem insert_perm (x : ℕ) (T : List (List ℕ)) : (insert x T).1.flatten.Perm (x::T.flatten) := by
  induction T generalizing x with
  | nil => simp [WebMu.Revised.RSKBumping.insert]
  | cons r rs ih =>
    have row := row_perm x r
    cases hb : (rowInsert x r).2 with
    | none =>
      simp [hb] at row
      simpa [WebMu.Revised.RSKBumping.insert,hb] using row.append_right rs.flatten
    | some b =>
      simp only [hb,Option.toList_some] at row
      have h := ((ih b).append_left (rowInsert x r).1).trans (by
        simpa [List.append_assoc] using row.append_right rs.flatten)
      simpa [WebMu.Revised.RSKBumping.insert,hb] using h

private theorem insert_data {π : ℕ→ℕ} (mono : Monotone π) (x : ℕ) (T : List (List ℕ))
    (f : fresh π x T.flatten) (g : rows π T) :
    rows π (insert x T).1 ∧
    weakInsert (π x) (T.map (List.map π)) =
      ((insert x T).1.map (List.map π),(insert x T).2) := by
  induction T generalizing x with
  | nil => simp [WebMu.Revised.RSKBumping.insert,weakInsert,rows,before,fresh]
  | cons r rs ih =>
    obtain ⟨rowOK,sep,rest⟩ := g
    have fx : fresh π x r := fun y hy=>f y (List.mem_append_left _ hy)
    have fr : fresh π x rs.flatten := fun y hy=>f y (List.mem_append_right _ hy)
    obtain ⟨out,bump,eqn⟩ := row_data mono x r fx rowOK
    have beforeTail : before π (rowInsert x r).1 rs.flatten := by
      intro a ha
      rcases out_mem _ _ ha with rfl|h
      · exact fr
      · exact sep _ h
    cases hb : (rowInsert x r).2 with
    | none =>
      simp [WebMu.Revised.RSKBumping.insert,weakInsert,hb,eqn,rows,out,beforeTail,rest]
    | some b =>
      obtain ⟨tail,teqn⟩ := ih b (sep _ (bump_mem _ _ hb)) rest
      have good : before π (rowInsert x r).1 (insert b rs).1.flatten := by
        intro a ha y hy same
        rcases List.mem_cons.mp ((insert_perm b rs).mem_iff.mp hy) with rfl|old
        · exact bump _ hb a ha same
        · exact beforeTail a ha y old same
      simp [WebMu.Revised.RSKBumping.insert,weakInsert,hb,eqn,teqn,rows,out,good,tail]

def blockBiword (π ρ : ℕ→ℕ) : ℕ → List ℕ → List (ℕ×ℕ)
  | _,[] => []
  | k,a::as => (π a,ρ k)::blockBiword π ρ (k+1) as

def weakTrace : List (ℕ×ℕ) → State → State
  | [],s => s
  | (a,b)::as,s =>
    let next:=weakInsert a s.p
    weakTrace as ⟨next.1,record next.2 b s.q⟩

private theorem map_record (π : ℕ→ℕ) (j a : ℕ) (q : List (List ℕ)) :
    (record j a q).map (List.map π)=record j (π a) (q.map (List.map π)) := by
  induction j generalizing q with
  | zero => cases q <;> simp [record]
  | succ j ih => cases q <;> simp [record,ih]

/-- The original weak two-line word produces both projected tables: the
record is placed in the actual row where the bumping process ended. -/
theorem both_projects {π : ℕ→ℕ} (mono : Monotone π) (ρ : ℕ→ℕ) (w : List ℕ)
    (decreasing : w.Pairwise (fun a b=>π a=π b → b<a)) :
    weakTrace (blockBiword π ρ 1 w) empty =
      ⟨(insertion w).map (List.map π),(recording w).map (List.map ρ)⟩ ∧ rows π (insertion w) := by
  have runAll (word : List ℕ) (k : ℕ) (s : State) (h : word.Pairwise (fun a b=>π a=π b → b<a))
      (previous : ∀a∈word,fresh π a s.p.flatten) (g : rows π s.p) :
      weakTrace (blockBiword π ρ k word) ⟨s.p.map (List.map π),s.q.map (List.map ρ)⟩ =
        ⟨(run k word s).p.map (List.map π),(run k word s).q.map (List.map ρ)⟩ ∧ rows π (run k word s).p := by
    induction word generalizing s k with
    | nil => exact ⟨rfl,g⟩
    | cons x xs ih =>
      obtain ⟨first,rest⟩ := List.pairwise_cons.mp h
      obtain ⟨next,agree⟩ := insert_data mono x s.p (previous _ (by simp)) g
      have old : ∀a∈xs,fresh π a (insert x s.p).1.flatten := by
        intro a ha y hy eqn
        rcases List.mem_cons.mp ((insert_perm x s.p).mem_iff.mp hy) with rfl|mem
        · exact first _ ha eqn.symm
        · exact previous a (by simp [ha]) _ mem eqn
      simpa [run,step,blockBiword,weakTrace,agree,map_record] using ih (k+1) (step k x s) rest old next
  exact runAll w 1 empty decreasing (by simp [empty,fresh]) trivial

private theorem weak_first (π ρ : ℕ→ℕ) (k : ℕ) (w : List ℕ) (s : State) :
    (weakTrace (blockBiword π ρ k w) s).p=weakRun (w.map π) s.p := by
  induction w generalizing k s with
  | nil => rfl
  | cons x xs ih => simp [weakTrace,blockBiword,weakRun,ih]

/-- A later occurrence of the same block label uses a smaller available
value. Thus the two insertion algorithms agree after projection in every
row and after every successive insertion. Equal block letters in distinct
rows increase numerically from top to bottom. -/
theorem insertion_projects {π : ℕ→ℕ} (mono : Monotone π) (w : List ℕ)
    (decreasing : w.Pairwise (fun a b=>π a=π b → b<a)) :
    weakRun (w.map π) []=(insertion w).map (List.map π) ∧ rows π (insertion w) := by
  obtain ⟨pair,h⟩ := both_projects mono id w decreasing
  have f:=congrArg State.p pair
  exact ⟨(weak_first π id 1 w empty).symm.trans f,h⟩

/-- The insertion table contains precisely the inventory of its input word. -/
theorem insertion_inventory (w : List ℕ) : (insertion w).flatten.Perm w := by
  have inventory (a : List ℕ) (k : ℕ) (s : State) :
      (run k a s).p.flatten.Perm (a++s.p.flatten) := by
    induction a generalizing s k with
    | nil => simp [run]
    | cons x xs ih =>
      have prev:=ih (k+1) (step k x s)
      have add := (insert_perm x s.p).append_left xs
      have perm : (xs++x::s.p.flatten).Perm (x::(xs++s.p.flatten)) := by
        simp
      exact prev.trans (add.trans perm)
  simpa [insertion,computation,empty] using inventory w 1 empty

end MuThree.Application.DualRSK
