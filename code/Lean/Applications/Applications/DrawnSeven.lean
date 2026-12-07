import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union
import Mathlib.Tactic

/-! Fitting orientations of the two marked seven-cell planar graphs in
Fig. 30 (main.tex 2088–2098). An edge is listed once in each drawing;
a bit chooses its tail. Vertex numbers increase lexicographically in the
PDF drawing coordinates (left to right, then bottom to top before the page
transform). The edge lists and marker roster come from the segment and
circle paths of figures/branched-flower-optimization.pdf, SHA-256
49864f519a6e0a44f36311c1f852e8630fa209c95e2a0716d20d7ef9d838773e.
Every marked corner has one less outgoing edge
than its valence and every unmarked corner has two less. -/
namespace MuThree.Application.DrawnSeven

abbrev Edge (n : ℕ) := Fin n × Fin n

def source {n} (e : Edge n) (b : Bool) : Fin n := if b then e.1 else e.2

def degree {n} : List (Edge n) → List Bool → Fin n → ℕ
  | e::es,b::bs,v => degree es bs v + (if source e b = v then 1 else 0)
  | _,_,_ => 0

def Fits {n} (es : List (Edge n)) (b : List Bool) (t : Fin n → ℕ) : Prop :=
  b.length=es.length ∧ ∀v,degree es b v=t v

def spend {n} (t : Fin n → ℕ) (u v : Fin n) := if u=v then t v-1 else t v

theorem fits_cons {n} (e : Edge n) (es : List (Edge n)) (b : Bool) (bs : List Bool) (t : Fin n → ℕ) :
    Fits (e::es) (b::bs) t ↔ 0<t (source e b) ∧ Fits es bs (spend t (source e b)) := by
  constructor
  · rintro ⟨len,h⟩
    have top:=h (source e b)
    simp [degree] at top
    refine ⟨by omega,by simpa using len,?_⟩
    intro v
    have atv:=h v
    by_cases he:source e b=v <;> simp [degree,spend,he] at * <;> omega
  · rintro ⟨pos,len,h⟩
    refine ⟨by simpa using len,?_⟩
    intro v
    have atv:=h v
    by_cases he:source e b=v
    · subst v
      simp [degree,spend] at *
      omega
    · simp [degree,spend,he] at *
      exact atv

def search {n} : List (Edge n) → (Fin n → ℕ) → Finset (List Bool)
  | [],t => if ∀v,t v=0 then {[]} else ∅
  | e::es,t =>
    (if 0<t (source e true) then (search es (spend t (source e true))).image (true::·) else ∅) ∪
    (if 0<t (source e false) then (search es (spend t (source e false))).image (false::·) else ∅)

theorem mem_search {n} (es : List (Edge n)) (t : Fin n → ℕ) (bs : List Bool) :
    bs∈search es t ↔ Fits es bs t := by
  induction es generalizing t bs with
  | nil =>
    by_cases h:∀v,t v=0
    · cases bs <;> simp [search,h,Fits,degree]
    · cases bs with
      | nil => simp [search,h,Fits,degree,eq_comm]
      | cons => simp [search,h,Fits]
  | cons e es ih =>
    cases bs with
    | nil =>
      by_cases a:0<t (source e true) <;> by_cases b:0<t (source e false) <;> simp [search,Fits,a,b]
    | cons b bs =>
      rw [fits_cons]
      cases b <;> by_cases a:0<t (source e true) <;> by_cases b:0<t (source e false) <;>
        simp [search,a,b,ih]

/-- The prescribed outdegree uses the valence in the very same edge list. -/
def target {n} (es : List (Edge n)) (marked : List (Fin n)) (v : Fin n) :=
  (es.countP (fun e=>e.1=v ∨ e.2=v)) - (if v∈marked then 1 else 2)

def chain : List (Edge 30) := [(0,2), (1,0), (3,1), (3,5), (4,2), (4,5), (6,4), (6,8), (7,5), (7,9), (8,9), (10,8), (10,12), (11,9), (11,13), (12,13), (14,12), (14,16), (15,13), (15,17), (16,17), (18,16), (18,20), (19,17), (19,21), (20,21), (22,20), (22,24), (23,21), (23,25), (24,25), (24,26), (27,25), (27,29), (28,26), (29,28)]
def chainMarked : List (Fin 30) := [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 22, 23, 25, 26, 27, 28, 29]
def branch : List (Edge 30) := [(0,1), (0,2), (1,4), (2,5), (3,7), (3,8), (4,9), (5,9), (5,10), (6,10), (6,11), (7,12), (8,13), (9,14), (10,15), (11,16), (12,17), (13,17), (13,18), (14,18), (14,19), (15,19), (15,20), (16,20), (17,21), (18,22), (19,23), (21,24), (21,25), (22,25), (22,26), (23,26), (24,27), (25,28), (27,29), (28,29)]
def branchMarked : List (Fin 30) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 26, 27, 28, 29]

theorem drawn_counts :
    (search chain (target chain chainMarked)).card = 34 ∧
    (search branch (target branch branchMarked)).card = 41 ∧
    2*chainMarked.length=48 ∧ 2*branchMarked.length=48 := by native_decide

/-- The lower-left oblique side of the shaded central hexagon is edge
19, with endpoints 14 and 18. Its two directions partition the full set. -/
theorem middle_edge :
    branch[19]?=some (14,18) ∧
    ((search branch (target branch branchMarked)).filter fun bs=>bs[19]?=some true).card = 25 ∧
    ((search branch (target branch branchMarked)).filter fun bs=>bs[19]?=some false).card = 16 := by
  native_decide

end MuThree.Application.DrawnSeven
