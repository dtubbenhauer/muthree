import Applications.FlagKwonCoordinates
import Mathlib.Tactic

/-! Kwon's reverse-column insertion, his barred alphabet and the
longest two-flag permutation in Lemma 4B.1. We keep the ordinary right
endpoint in Kwon's native word until applying the alphabet involution
to its recording table. -/
namespace MuThree.Application.FlagKwon
open FlagKwonCoordinates FlagLongest DualRSK PermutationRank MuThree.FlagLabels
open WebMu.Revised.RSKBumping

structure Rectangle (r d : ℕ) where
  cols : List (List ℕ)
  width : cols.length=d
  height (c) (h : c∈cols) : c.length=r
  order (c) (h : c∈cols) : c.Pairwise (·<·)
  alphabet (c) (h : c∈cols) (z) (j : z∈c) : 1≤z ∧ z≤2*r
  rowOrder : cols.Pairwise (fun c e => ∀i a b : ℕ,c[i]?=some a → e[i]?=some b → a≤b)

def changeRight (r : ℕ) (a : ℕ×ℕ) := (a.1,flip r a.2)
def nativeOrder (a b : ℕ×ℕ) := b.2<a.2 ∨ (a.2=b.2 ∧ b.1≤a.1)

/-- In a reverse-shaped column the scan runs upward and bumps on
old ≤ new in the native alphabet. -/
def reverseColumn (le : ℕ→ℕ→Bool) (x : ℕ) : List ℕ→ List ℕ×Option ℕ
  | [] => ([x],none)
  | y::ys => if le y x then (x::ys,some y) else
      let a:=reverseColumn le x ys; (y::a.1,a.2)
def barLE (a b : ℕ) := decide (b≤a)
theorem barred_bump (x : ℕ) (r : List ℕ) : reverseColumn barLE x r=weakRow x r := by
  induction r with
  | nil => rfl
  | cons y ys ih => simp [reverseColumn,weakRow,barLE,ih]

/-- For Kwon's rectangular source η and ζ both vanish; κ starts from
the empty tableau. In column coordinates ordered from right to left and
read from bottom to top its insertion on the barred alphabet is weak
row insertion by barred_bump. Its recording alphabet is still unbarred. -/
def nativeTrace (word : List (ℕ×ℕ)) := weakTrace word empty

/-- A native Kwon instance. The crossing matrix is recorded by its list of
interval copies [i,j), j>r. Equations (3.1)--(3.4) and (5.4)--(5.7)
give the orthogonal split at r, the low column complement and the raw
unbarred recording columns. This input has no numerical permutation,
standardized tableau, Bruhat condition or ordinary RSK hypothesis. -/
structure Native {r d : ℕ} (T : Rectangle r d) where
  copies : List (ℕ×ℕ)
  endpoints (a) (h : a∈copies) : 1≤a.1 ∧ a.1≤r ∧ r<a.2 ∧ a.2≤2*r
  insertion (word : List (ℕ×ℕ)) (order : word.Pairwise nativeOrder) (entries : word.Perm copies) :
    nativeTrace word=⟨lowTable r T.cols,highTable r T.cols⟩

/-- Native matrix of the chosen orbit and characteristic-free rank
definition of its longest permutation. The partial ranks count the
interval copies that meet both specified arms. -/
structure Orbit {r d : ℕ} (T : Rectangle r d) (D : ℕ) where
  left : Arm D r
  right : Arm D r
  w : Perm D
  maximal : Maximal right.cuts left.cuts w
  data : Native T
  grid (a b : ℕ) : rank w (right.cut b) (left.cut a)=CDF (data.copies.map (changeRight r)) a b

/-- Classical Robinson--Schensted symmetry and inverse algorithm on
permutation words, and Schensted's decreasing-subsequence theorem. -/
structure Schensted where
  symmetry {D : ℕ} (w : Perm D) : recording (word w)=insertion (word w.symm)
  inverse {D : ℕ} (x y : Perm D) (eq : computation (word x)=computation (word y)) : x=y
  rowsBound : SchenstedReference

private theorem mapRecording (f : ℕ→ℕ) (n x : ℕ) (Q : List (List ℕ)) :
    (record n x Q).map (List.map f)=record n (f x) (Q.map (List.map f)) := by
  induction n generalizing Q with
  | zero => cases Q <;> simp [record]
  | succ n ih => cases Q <;> simp [record,ih]

private theorem native_to_normal (r : ℕ) (t : List (ℕ×ℕ)) (s : State) :
    weakTrace (t.map (changeRight r)) ⟨s.p,s.q.map (List.map (flip r))⟩ =
      ⟨(weakTrace t s).p,(weakTrace t s).q.map (List.map (flip r))⟩ := by
  induction t generalizing s with
  | nil => rfl
  | cons z zs ih =>
    rcases z with ⟨a,b⟩
    simp only [List.map_cons,changeRight,weakTrace]
    rw [←mapRecording]
    exact ih ⟨(weakInsert a s.p).1,record (weakInsert a s.p).2 b s.q⟩

private theorem block_length (π ρ : ℕ→ℕ) (k : ℕ) (w : List ℕ) : (blockBiword π ρ k w).length=w.length := by
  induction w generalizing k with
  | nil => rfl
  | cons x xs ih => simp [blockBiword,ih]

private theorem block_at (π ρ : ℕ→ℕ) (k : ℕ) (w : List ℕ) (i : ℕ) (hi : i<w.length) :
    (blockBiword π ρ k w)[i]'(by rwa [block_length])=(π w[i],ρ (k+i)) := by
  induction w generalizing i k with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [blockBiword]
    | succ j => simpa [blockBiword,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih (k+1) j (by simpa using hi)

theorem read_biword {D r : ℕ} (L R : Arm D r) (w : Perm D) :
    blockBiword L.block R.block 1 (word w)=biword L R w := by
  apply List.ext_getElem
  · simp [block_length,word,biword]
  · intro i hi hj
    rw [block_at _ _ _ _ _ (by simpa [block_length] using hi)]
    simp [word,biword,Nat.add_comm]

private theorem normalized {r d D : ℕ} (T : Rectangle r d) (G : Orbit T D) :
    weakTrace (biword G.left G.right G.w) empty = ⟨rawRows false r T.cols,rawRows true r T.cols⟩ := by
  let b:=biword G.left G.right G.w
  have inside (z) (hz : z∈b) : (0<z.1 ∧ z.1≤r) ∧ (0<z.2 ∧ z.2≤r) := by
    rcases List.mem_map.mp hz with ⟨i,_,rfl⟩
    exact ⟨⟨G.left.positive _,G.left.bounded _⟩,G.right.positive _,G.right.bounded _⟩
  have region (z) (hz : z∈G.data.copies) : changeRight r (changeRight r z)=z := by
    obtain ⟨_,_,_,h⟩:=G.data.endpoints z hz
    apply Prod.ext
    · rfl
    change 2*r+1-(2*r+1-z.2)=z.2; omega
  have source : b.Perm (G.data.copies.map (changeRight r)) := by
    apply same_cells (fun z hz=>⟨(inside _ hz).1.1,(inside _ hz).2.1⟩)
    · intro a ha
      obtain ⟨z,hz,rfl⟩:=List.mem_map.mp ha
      obtain ⟨pos,_,_,top⟩:=G.data.endpoints z hz
      exact ⟨pos,show 0<2*r+1-z.2 by omega⟩
    · exact fun i j=>(biword_rank _ _ _ _ _).trans (G.grid i j)
  have physical : (b.map (changeRight r)).Perm G.data.copies := by
    have eqn : (G.data.copies.map (changeRight r)).map (changeRight r)=G.data.copies := by
      rw [List.map_map]
      exact (List.map_congr_left (g:=id) (fun z hz=>region z hz)).trans (List.map_id _)
    simpa only [eqn] using source.map (changeRight r)
  have sorted : (b.map (changeRight r)).Pairwise nativeOrder := by
    apply List.pairwise_map.mpr
    have old:=biword_sorted _ _ _ G.maximal
    apply List.Pairwise.imp_of_mem _ old
    intro a c ha hc asc
    obtain ⟨_,la⟩:=(inside a ha).2
    obtain ⟨_,lc⟩:=(inside c hc).2
    rcases asc with lt|⟨eq,le⟩
    · exact Or.inl (show 2*r+1-c.2<2*r+1-a.2 by omega)
    · exact Or.inr ⟨by simp [changeRight,eq],le⟩
  have twice : (b.map (changeRight r)).map (changeRight r)=b := by
    rw [List.map_map]
    apply Eq.trans _ (List.map_id b)
    apply List.map_congr_left
    intro z hz
    obtain ⟨_,h⟩:=(inside z hz).2
    apply Prod.ext
    · rfl
    change 2*r+1-(2*r+1-z.2)=z.2; omega
  have native := G.data.insertion _ sorted physical
  have trace := native_to_normal r (b.map (changeRight r)) empty
  change weakTrace (b.map (changeRight r)) empty=_ at native
  rw [twice,native] at trace
  simpa [transformed,empty] using trace

/-- Both ordinary tableaux, with one-based numbering and top-to-bottom ties,
for any longest two-flag representative whose orbit is given by the native
Kwon matrix. No insertion step, shift or label choice depends on a prime. -/
theorem arrays {r d D : ℕ} (T : Rectangle r d) (G : Orbit T D) (R : Schensted) :
    computation (word G.w) = ⟨standardized (rawRows false r T.cols),standardized (rawRows true r T.cols)⟩ ∧
    LongestDecreasingBound (word G.w) d := by
  have df := decreases G.w G.maximal _ G.left.same
  obtain ⟨trace,ok⟩:=both_projects G.left.monotone G.right.block _ df
  rw [read_biword,normalized T G] at trace
  have left := congrArg State.p trace
  have right := congrArg State.q trace
  change rawRows false r T.cols=(insertion (word G.w)).map (List.map G.left.block) at left
  change rawRows true r T.cols=(recording (word G.w)).map (List.map G.right.block) at right
  have invers := max_inverse G.w G.maximal
  have dr := decreases G.w.symm invers _ G.right.same
  have qok := (insertion_projects G.right.monotone _ dr).2
  rw [←R.symmetry] at qok
  have perm (w : Perm D) := (insertion_inventory (word w)).trans (word_perm w)
  have pos (B : Arm D r) (z : ℕ) (h : z∈List.range' 1 D) : 0<B.block z := by
    obtain ⟨i,hi,eq⟩:=List.mem_range'.mp h
    simpa [eq,Nat.add_comm] using B.positive ⟨i,hi⟩
  have lp := standardization ok (perm G.w) (fun _ _ _ _ h=>G.left.monotone h)
    (fun z hz=>pos _ z ((perm _).mem_iff.mp hz))
  have qperm : (recording (word G.w)).flatten.Perm (List.range' 1 D) := R.symmetry G.w ▸ perm G.w.symm
  have rp := standardization qok qperm (fun _ _ _ _ h=>G.right.monotone h)
    (fun z hz=>pos _ z (qperm.mem_iff.mp hz))
  rw [←left] at lp; rw [←right] at rp
  refine ⟨?_,?_⟩
  · rw [lp,rp]; rfl
  · simpa only [T.width] using avoids_from_flag_arrays R.rowsBound (word G.w) r T.cols
      ((word_perm _).nodup_iff.mpr (List.nodup_range' _)) lp.symm

end MuThree.Application.FlagKwon
