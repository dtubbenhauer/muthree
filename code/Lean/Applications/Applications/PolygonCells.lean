import MuThree.BinaryGeometryDigonLaw
import Mathlib.Tactic

/-! Rooted, ordered polygon dissections. Each new cell is joined along
one still unused side of an earlier cell. Its own gluing side is numbered
zero. Other sides of a cell may be adjacent and corners have no valence
bound. This is the usual ear-removal presentation in reverse order. -/
namespace MuThree.Application.Polygon
open BinaryGeometry BinaryGeometry.Web BinaryGeometry.PrismCut BinaryGeometry.PrismFold
open BinaryGeometry.PrismEvaluation BinaryGeometry.Cells
open scoped BigOperators

def size {n : ℕ} (e : Fin (n+1) → ℕ) (i : Fin (n+1)) := 6+2*e i
abbrev Side {n : ℕ} (e : Fin (n+1) → ℕ) := Σ i, Fin (size e i)
def child {n : ℕ} (j : Fin n) := j.succ
def childSide {n e} (j : Fin n) : Side (n:=n) e := ⟨child j,⟨0,by simp [size]⟩⟩

structure Dissection (n : ℕ) where
  excess : Fin (n+1) → ℕ
  /-- An oriented side on the old boundary, with its actual cell index. -/
  parent : Fin n → Side excess
  earlier (j) : (parent j).1.val ≤ j.val
  distinct : Function.Injective parent
  free (j z : Fin n) : parent j≠childSide z

def step {n e} (s : Side (n:=n) e) : Side e :=
  ⟨s.1,⟨if s.2.val+1<size e s.1 then s.2.val+1 else 0,by split <;> simp_all [size]⟩⟩

def back {n e} (s : Side (n:=n) e) : Side e :=
  ⟨s.1,⟨if s.2.val=0 then size e s.1-1 else s.2.val-1,by have := s.2.isLt; split <;> omega⟩⟩

def polygons {n} (T : Dissection n) : BinaryGeometry.Disk.Cells (Side T.excess) where
  next := step
  prev := back
  mate := id
  glued _ := false
  next_prev := by
    rintro ⟨c,j⟩
    apply congrArg (Sigma.mk c)
    apply Fin.ext
    have id (x b : ℕ) (hx : x<b) :
        (if (if x=0 then b-1 else x-1)+1<b then (if x=0 then b-1 else x-1)+1 else 0)=x := by
      by_cases h : x=0 <;> simp only [if_pos,if_neg,h,↓reduceIte] <;> split <;> omega
    exact id _ _ j.isLt
  prev_next := by
    rintro ⟨c,j⟩
    apply congrArg (Sigma.mk c)
    apply Fin.ext
    have id (x b : ℕ) (hx : x<b) :
        (if (if x+1<b then x+1 else 0)=0 then b-1 else (if x+1<b then x+1 else 0)-1)=x := by
      by_cases h : x+1<b <;> simp [h] <;> omega
    exact id _ _ j.isLt
  mate_mate _ := rfl
  glued_mate _ := rfl
  distinct_mate := by simp
  isolated_next := by simp
  isolated_prev := by simp

def roster {n} (T : Dissection n) : Roster _ (polygons T) where
  F := Fin (n+1)
  cells := List.finRange _
  nodup := List.nodup_finRange _
  excess := T.excess
  cell := Sigma.fst
  pos s := s.2.val
  hit _ := List.mem_finRange _
  bound s := s.2.isLt
  «all» f _ k hk := ⟨⟨f,⟨k,hk⟩⟩,rfl,rfl⟩
  uniq := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h t
    change i=j at h
    subst j
    exact congrArg (Sigma.mk i) (Fin.ext t)
  next := by
    rintro ⟨i,j⟩
    exact ⟨rfl,by unfold advance; rfl⟩

abbrev Hub {n} (T : Dissection n) := Band (Side T.excess)
def place {n} {T : Dissection n} : Hub T → Fin (n+1)
  | .inner i | .outer i => i.1

def paint {n} {T : Dissection n} : Hub T → Bool
  | .inner i => decide (i.2.val%2=1)
  | .outer i => !decide (i.2.val%2=1)

def start {n} (T : Dissection n) := disjointPrisms (polygons T)
def left {n} (T : Dissection n) (j : Fin n) : Hub T := .outer (T.parent j)
def right {n} (T : Dissection n) (j : Fin n) : Hub T := .outer (childSide j)

def stage {n} (T : Dissection n) : ℕ → Graph (Hub T)
  | 0 => start T
  | k+1 => if h : k<n then joinAt (stage T k) (left T ⟨k,h⟩) (right T ⟨k,h⟩) else stage T k

def Preserves {H} (g : Graph H) (cut : H→Bool) := ∀h : H×Port,cut h.1=cut (g.partner h).1
def Colored {H} (g : Graph H) (col : H→Bool) := ∀h : H×Port,col (g.partner h).1=!(col h.1)

theorem start_preserves {n} (T : Dissection n) (cut : Fin (n+1)→Bool) : Preserves (start T) (cut ∘ place) := by
  rintro ⟨h,k⟩; cases h <;> cases k <;> rfl

private theorem step_flip {n e} (s : Side (n:=n) e) :
    decide ((step s).2.val%2=1) = !decide (s.2.val%2=1) := by
  have := s.2.isLt
  dsimp [step,size] at *
  split <;> by_cases p : s.2.val%2=1 <;> simp_all <;> omega

private theorem back_flip {n e} (s : Side (n:=n) e) :
    decide ((back s).2.val%2=1) = !decide (s.2.val%2=1) := by
  have formula (a i : ℕ) (hi : i<6+2*a) :
      decide ((if i=0 then 6+2*a-1 else i-1)%2=1) = !decide (i%2=1) := by
    by_cases h : i=0 <;> by_cases q : i%2=1 <;> simp [h,q] <;> omega
  exact formula _ _ s.2.isLt

theorem initially_colored {n} (T : Dissection n) : Colored (start T) paint := by
  rintro ⟨h,k⟩
  cases h <;> cases k <;> simp [start,disjointPrisms,prism,polygons,paint,step_flip,back_flip]

theorem preserve_join {H} [DecidableEq H] (g : Graph H) {cut : H→Bool} (hg : Preserves g cut)
    (a b : H) (same : cut a=cut b) : Preserves (joinAt g a b) cut := by
  intro h
  have lead := hg h
  dsimp [joinAt]
  split
  · rename_i ha
    exact lead.trans ((congrArg cut ha).trans (same.trans (hg (b,flipPort (g.partner h).2))))
  · split
    · rename_i hb
      exact lead.trans ((congrArg cut hb).trans (same.symm.trans (hg (a,flipPort (g.partner h).2))))
    · exact lead

theorem preserved {n} (T : Dissection n) (cut : Fin (n+1)→Bool) (t : ℕ)
    (ok : ∀ j : Fin n,j.val<t → cut (T.parent j).1=cut (child j)) :
    Preserves (stage T t) (cut ∘ place) := by
  induction t with
  | zero => exact start_preserves T cut
  | succ t ih =>
    rw [stage]
    have old := ih (fun j lt => ok j (by omega))
    split
    · rename_i ht
      exact preserve_join _ old _ _ (ok ⟨t,ht⟩ (by simp))
    · exact old

theorem available {n} (T : Dissection n) (h : Hub T) (t : ℕ) :
    (stage T t).live h=true ↔ ∀j : Fin n,j.val<t → h≠left T j ∧ h≠right T j := by
  induction t with
  | zero => simp [stage,start,disjointPrisms]
  | succ t ih =>
    simp only [stage]
    split
    · rename_i ht
      simp only [joinAt,Bool.and_eq_true,decide_eq_true_eq,ih]
      constructor
      · rintro ⟨old,last⟩ j less
        by_cases v : j.val=t
        · exact (show j=⟨t,ht⟩ from Fin.ext v) ▸ last
        · exact old j (by omega)
      · intro good
        exact ⟨fun j l => good j (by omega),good ⟨t,ht⟩ (by simp)⟩
    · rw [ih]; constructor
      · intro h j _; exact h j (by have := j.isLt;omega)
      · intro h j _; exact h j (by omega)

end MuThree.Application.Polygon
