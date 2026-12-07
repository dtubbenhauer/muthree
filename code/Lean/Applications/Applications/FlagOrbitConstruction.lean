import Applications.FlagKwon
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Fin

/-! Construct the two ordered partial flags and their longest permutation
from the copies in the native interval multiset. Right and left sorting
reverse one another's block ties, including repeated copies of a cell. -/
noncomputable section
namespace MuThree.Application.FlagOrbitConstruction
open FlagKwon FlagKwonCoordinates FlagLongest PermutationRank
open scoped BigOperators

variable {D r : ℕ}
def keyR (L R : Fin D→ℕ) (i : Fin D) : ℕ ×ₗ (ℕᵒᵈ ×ₗ Fin D) :=
  toLex (R i,toLex (OrderDual.toDual (L i),i))
def keyL (L R : Fin D→ℕ) (i : Fin D) : ℕ ×ₗ (ℕᵒᵈ ×ₗ (Fin D)ᵒᵈ) :=
  toLex (L i,toLex (OrderDual.toDual (R i),OrderDual.toDual i))

def rightOrder (L R : Fin D→ℕ) := Tuple.sort (keyR L R)
def leftOrder (L R : Fin D→ℕ) := Tuple.sort (keyL L R)
def rep (L R : Fin D→ℕ) := (rightOrder L R).trans (leftOrder L R).symm

private theorem keyR_le (L R : Fin D→ℕ) {i j : Fin D} :
    keyR L R i≤keyR L R j ↔ R i < R j ∨ R i=R j ∧ (L j < L i ∨ L i=L j ∧ i ≤ j) := by
  simp [keyR,Prod.Lex.toLex_le_toLex]
private theorem keyL_le (L R : Fin D→ℕ) {i j : Fin D} :
    keyL L R i≤keyL L R j ↔ L i < L j ∨ L i=L j ∧ (R j < R i ∨ R i=R j ∧ j ≤ i) := by
  simp [keyL,Prod.Lex.toLex_le_toLex]

theorem right_mono (L R : Fin D→ℕ) : Monotone (R ∘ rightOrder L R) := by
  intro i j h
  rcases (keyR_le L R).mp (Tuple.monotone_sort (keyR L R) h) with q|⟨q,_⟩
  · exact q.le
  · exact q.le
theorem left_mono (L R : Fin D→ℕ) : Monotone (L ∘ leftOrder L R) := by
  intro i j h
  rcases (keyL_le L R).mp (Tuple.monotone_sort (keyL L R) h) with q|⟨q,_⟩
  · exact q.le
  · exact q.le

@[simp] theorem rep_left (L R : Fin D→ℕ) (i : Fin D) :
    leftOrder L R (rep L R i)=rightOrder L R i := by simp [rep]
@[simp] theorem rep_right (L R : Fin D→ℕ) (i : Fin D) :
    rightOrder L R ((rep L R).symm i)=leftOrder L R i := by simp [rep]

/-- Within a fixed right block even equal endpoint copies have opposite
tie ordering in the two full flags. -/
theorem right_down (L R : Fin D→ℕ) {i j : Fin D} (lt : i<j)
    (same : R (rightOrder L R i)=R (rightOrder L R j)) : rep L R j<rep L R i := by
  by_contra! back
  have r := (keyR_le L R).mp (Tuple.monotone_sort (keyR L R) lt.le)
  have l := (keyL_le L R).mp (Tuple.monotone_sort (keyL L R) back)
  simp only [show Tuple.sort (keyR L R)=rightOrder L R from rfl] at r
  simp only [show Tuple.sort (keyL L R)=leftOrder L R from rfl,rep_left] at l
  have distinct : (rightOrder L R i).val≠(rightOrder L R j).val :=
    fun h=>(rightOrder L R).injective.ne lt.ne (Fin.ext h)
  simp only [Fin.le_def] at r l
  omega

theorem left_down (L R : Fin D→ℕ) {i j : Fin D} (lt : i<j)
    (same : L (leftOrder L R i)=L (leftOrder L R j)) : (rep L R).symm j<(rep L R).symm i := by
  by_contra! back
  have l := (keyL_le L R).mp (Tuple.monotone_sort (keyL L R) lt.le)
  have rr := (keyR_le L R).mp (Tuple.monotone_sort (keyR L R) back)
  simp only [show Tuple.sort (keyL L R)=leftOrder L R from rfl] at l
  simp only [show Tuple.sort (keyR L R)=rightOrder L R from rfl,rep_right] at rr
  have distinct : (leftOrder L R i).val≠(leftOrder L R j).val :=
    fun h=>(leftOrder L R).injective.ne lt.ne (Fin.ext h)
  simp only [Fin.le_def] at l rr
  omega

def extend (f : Fin D→ℕ) (i : ℕ) := if h : 0<D then f ⟨min (i-1) (D-1),by omega⟩ else 0
theorem extend_at (f : Fin D→ℕ) (i : Fin D) : extend f (i.val+1)=f i := by
  have h:=i.isLt
  simp [extend,show 0<D by omega,show i.val≤D-1 by omega]
theorem extend_mono (f : Fin D→ℕ) (h : Monotone f) : Monotone (extend f) := by
  intro a b ab
  by_cases pos : 0<D
  · simp [extend,pos]
    exact h (by change min (a-1) (D-1)≤min (b-1) (D-1);omega)
  · simp [extend,pos]

def cut (f : Fin D→ℕ) (a : ℕ) := (Finset.univ.filter (fun i=>f i≤a)).card

theorem cut_initial (f : Fin D→ℕ) (h : Monotone f) (i : Fin D) (t : ℕ) :
    f i≤t ↔ i.val<cut f t := by
  constructor
  · intro hi
    have sub : Finset.Iic i⊆Finset.univ.filter (fun j=>f j≤t) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(h (Finset.mem_Iic.mp hj)).trans hi⟩
    have len:=Finset.card_le_card sub
    simpa [Fin.card_Iic,cut,Nat.succ_le_iff] using len
  · contrapose!
    intro ht
    have sub : Finset.univ.filter (fun j=>f j≤t)⊆Finset.Iio i := by
      intro j hj
      by_contra! ne
      have ord : i≤j := le_of_not_gt (by simpa using ne)
      have hv := (Finset.mem_filter.mp hj).2
      exact ht.not_ge ((h ord).trans hv)
    simpa [Fin.card_Iio,cut] using Finset.card_le_card sub

def arm (f : Fin D→ℕ) (mono : Monotone f) (positive : ∀i,0<f i) (bounded : ∀i,f i≤r) : Arm D r where
  block := extend f
  monotone := extend_mono f mono
  positive i := (extend_at f i).symm ▸ positive i
  bounded i := (extend_at f i).symm ▸ bounded i
  cut := cut f
  initial i t := by rw [extend_at];exact cut_initial f mono i t

private theorem clamp (w : Perm D) (a b : ℕ) : rank w a b=rank w (min a D) (min b D) := by
  apply Finset.sum_congr rfl
  intro i _
  simp [i.isLt,(w i).isLt]

private theorem block_at (f : Fin D→ℕ) (hf : Monotone f) (pos : ∀i,0<f i) (bounded : ∀i,f i≤r)
    (w : Perm D) (down : ∀i j : Fin D,i<j → f i=f j → w j<w i) (i : ℕ) (hi : i≤D) :
    ∃a b, a∈Set.range (cut f) ∧ b∈Set.range (cut f) ∧ a≤ i ∧ i≤b ∧ Down w a b := by
  by_cases endPos : i=D
  · subst i
    have top : cut f r=D := by simp [cut,Finset.filter_true_of_mem (fun i _=>bounded i)]
    exact ⟨D,D,⟨r,top⟩,⟨r,top⟩,le_rfl,le_rfl,fun x y hx _ _=>(Nat.not_le_of_lt x.isLt hx).elim⟩
  have ii : i<D := by omega
  let s : Fin D:=⟨i,ii⟩
  let t:=f s
  have positive : 0<t := pos s
  have before : cut f (t-1)≤ i := by
    have h:=cut_initial f hf s (t-1)
    change (t≤t-1 ↔ i<cut f (t-1)) at h
    omega
  have after : i<cut f t := (cut_initial f hf s t).mp le_rfl
  refine ⟨cut f (t-1),cut f t,⟨_,rfl⟩,⟨_,rfl⟩,before,after.le,?_⟩
  intro a b lo ab hi'
  have lo' : ¬f a≤t-1 := fun h=>(Nat.not_lt_of_ge lo) ((cut_initial f hf a _).mp h)
  have hi'' : f b≤t := (cut_initial _ hf b _).mpr hi'
  have ab' := hf ab.le
  apply down _ _ ab
  omega

private theorem rep_maximal (L R : Fin D→ℕ) (lp : ∀i,0<L i) (lb : ∀i,L i≤r)
    (rp : ∀i,0<R i) (rb : ∀i,R i≤r) :
    Maximal (Set.range (cut (R ∘ rightOrder L R))) (Set.range (cut (L ∘ leftOrder L R))) (rep L R) := by
  intro v same x y
  rw [clamp (rep L R) x y,clamp v x y]
  let s:=min y D
  have first (i : ℕ) (hit : i∈Set.range (cut (R ∘ rightOrder L R))) : rank (rep L R) i s≤rank v i s := by
    obtain ⟨a,b,ha,hb,lo,hi,dec⟩ := block_at (L ∘ leftOrder L R) (left_mono L R)
      (fun i=>lp _) (fun i=>lb _) (rep L R).symm (fun i j=>left_down L R) s (min_le_right ..)
    have endRanks (j : ℕ) (hj : j∈Set.range (cut (L ∘ leftOrder L R))) :
        rank (rep L R).symm j i≤rank v.symm j i := by
      rw [inverse_rank,inverse_rank,same _ hit _ hj]
    have h := interpolate (rep L R).symm v.symm lo hi dec (endRanks a ha) (endRanks b hb)
    simpa [inverse_rank] using h
  obtain ⟨a,b,ha,hb,lo,hi,dec⟩ := block_at (R ∘ rightOrder L R) (right_mono L R)
    (fun i=>rp _) (fun i=>rb _) (rep L R) (fun i j=>right_down L R) (min x D) (min_le_right ..)
  exact interpolate (rep L R) v lo hi dec (first a ha) (first b hb)

def cell {d : ℕ} {T : Rectangle r d} (N : Native T) (size : N.copies.length=D) (i : Fin D) : ℕ×ℕ :=
  changeRight r (N.copies[i.val]'(size.symm ▸ i.isLt))

theorem cell_region {d : ℕ} {T : Rectangle r d} (N : Native T) (size : N.copies.length=D) (i : Fin D) :
    0<(cell N size i).1 ∧ (cell N size i).1≤r ∧
    0<(cell N size i).2 ∧ (cell N size i).2≤r := by
  let z:=N.copies[i.val]'(size.symm ▸ i.isLt)
  obtain ⟨h,k,l,m⟩:=N.endpoints z (List.getElem_mem _)
  change 0<z.1 ∧ z.1≤r ∧ 0<2*r+1-z.2 ∧ 2*r+1-z.2≤r
  omega

theorem cell_list {d : ℕ} {T : Rectangle r d} (N : Native T) (size : N.copies.length=D) :
    List.ofFn (cell N size)=N.copies.map (changeRight r) := by
  apply List.ext_getElem
  · simp [size]
  · intro i hi hj; simp [cell]

/-- Sort every source interval copy twice. The domain uses increasing right
block, then decreasing left block, then increasing copy number. The codomain
uses increasing left block, then decreasing right block and copy number. The
relative permutation is thereby fixed even for a cell of arbitrary multiplicity. -/
def orbit {d : ℕ} {T : Rectangle r d} (N : Native T) (size : N.copies.length=D) : Orbit T D := by
  let L := fun i=>(cell N size i).1
  let R := fun i=>(cell N size i).2
  have lp i : 0<L i := (cell_region N size i).1
  have lb i : L i≤r := (cell_region N size i).2.1
  have rp i : 0<R i := (cell_region N size i).2.2.1
  have rb i : R i≤r := (cell_region N size i).2.2.2
  let A:=arm (L ∘ leftOrder L R) (left_mono L R) (fun i=>lp _) (fun i=>lb _)
  let B:=arm (R ∘ rightOrder L R) (right_mono L R) (fun i=>rp _) (fun i=>rb _)
  refine ⟨A,B,rep L R,rep_maximal L R lp lb rp rb,N,?_⟩
  intro a b
  rw [←biword_rank]
  have actual : biword A B (rep L R)=List.ofFn (cell N size ∘ rightOrder L R) := by
    apply List.ext_getElem
    · simp [biword]
    · intro i hi hj
      simp [biword,A,B,arm,extend_at,Function.comp_apply,L,R]
  have cells := (rightOrder L R).ofFn_comp_perm (cell N size)
  rw [actual,←cell_list N size]
  exact cells.countP_eq _

@[simp] theorem orbit_data {d : ℕ} {T : Rectangle r d} (N : Native T) (size : N.copies.length=D) :
    (orbit N size).data=N := rfl

private theorem row_difference (w : Perm D) (i : Fin D) (s : ℕ) :
    rank w (i.val+1) s = rank w i.val s+(if (w i).val<s then 1 else 0) := by
  classical
  unfold rank
  calc
    _ = ∑j : Fin D, ((if j.val< i.val ∧ (w j).val<s then 1 else 0) +
          if j=i then (if (w i).val<s then 1 else 0) else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases e : j=i
      · subst j; simp
      · have ne : j.val≠i.val := fun h=>e (Fin.ext h)
        split_ifs <;> omega
    _ = _ := by rw [Finset.sum_add_distrib]; simp

theorem same_ranks {v w : Perm D} (eqn : ∀a b,rank v a b=rank w a b) : v=w := by
  ext i
  have t (s : ℕ) := row_difference v i s
  simp only [eqn] at t
  have x:=t ((w i).val+1)
  have y:=t ((v i).val+1)
  rw [row_difference w] at x y
  split_ifs at x y <;> omega

/-- Any other longest permutation of the same native rank grid is equal
to the one constructed by the two explicit sorts. -/
theorem unique {d : ℕ} {T : Rectangle r d} (N : Native T) (size : N.copies.length=D) (v : Perm D)
    (largest : Maximal (orbit N size).right.cuts (orbit N size).left.cuts v)
    (grid : ∀a b,rank v ((orbit N size).right.cut b) ((orbit N size).left.cut a)=
      CDF (N.copies.map (changeRight r)) a b) : v=(orbit N size).w := by
  let G:=orbit N size
  have same : SameFlags G.right.cuts G.left.cuts v G.w := by
    rintro _ ⟨b,rfl⟩ _ ⟨a,rfl⟩
    exact (grid a b).trans (G.grid a b).symm
  have v_le:=G.maximal v same
  have w_le:=largest G.w (fun a ha b hb=>(same a ha b hb).symm)
  exact same_ranks (fun a b=>(w_le a b).antisymm (v_le a b))
end MuThree.Application.FlagOrbitConstruction
