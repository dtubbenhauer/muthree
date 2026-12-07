import MuThree.AffineYoungPaths
import MuThree.AffineBandBound

namespace MuThree.Affine.Band

def straightRow (t : Nat) : Shape := fun r=>if r=0 then t else 0
def straightCol (t : Nat) : Shape := fun r=>if r<t then 1 else 0

theorem area_le (u : Shape) (n d : Nat) (small : n≤d) : area u n≤area u d := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le small
  induction s with
  | zero => simp
  | succ s ih => exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

theorem prefix_le_size (u : Shape) (size : sizeIs u d) (r : Nat) : area u r≤d := by
  obtain ⟨L,fit,eq⟩ := size
  by_cases small : r≤L
  · exact Nat.le_trans (area_le u _ _ small) (Nat.le_of_eq eq)
  · have tail : fits u r := fun i hi=>fit _ (by omega)
    have same := unique_size u ⟨L,fit,eq⟩ ⟨r,tail,rfl⟩
    omega

theorem short_partition (u : Shape) (part : partition u) (size : sizeIs u t) (small : t≤2) :
    u=straightRow t ∨ u=straightCol t := by
  by_cases z : u 1=0
  · have fit := fit_from u part z
    have actual := unique_size u size ⟨1,fit,rfl⟩
    change t=0+u 0 at actual
    left;funext r
    by_cases zero : r=0
    · subst r;simp [straightRow];omega
    · simp [straightRow,zero,fit r (by omega)]
  · have cap := prefix_le_size u size 3
    have mono := part.1 0
    change u 1≤u 0 at mono
    change 0+u 0+u 1+u 2≤t at cap
    have z2 : u 2=0 := by omega
    have high := fit_from u part z2
    right;funext r
    by_cases a : r=0
    · subst r;simp [straightCol,show 0<t by omega];omega
    · by_cases b : r=1
      · subst r;simp [straightCol,show 1<t by omega];omega
      · simp [straightCol,show ¬r<t by omega,high r (by omega)]

noncomputable def freq (l : List Shape) (u : Shape) : Nat := by
  classical
  exact l.count u

/-- The branching rule for skew characters, the row/column Pieri laws,
and dominance of every highest weight in End(V(u)) by u−w₀u. These laws
range over arbitrary intermediate partitions. -/
structure LowDegreeLaws (R : SchurData m K) where
  row_dimension : ∀t,R.standardDegree (straightRow t)=1
  column_dimension : ∀t,R.standardDegree (straightCol t)=1
  horizontal_pieri : ∀u s t, partition u → partition s → R.lr s (straightRow t) u≤1
  vertical_pieri : ∀u s t, partition u → partition s → R.lr s (straightCol t) u≤1
  branching : ∀n u s t, partition u → partition s → fits u n → fits s n →
    freq (paths n s t) u = symSum (R.parts t) (fun tau=>R.lr s tau u*R.standardDegree tau)
  end_dominance : ∀u, partition u → fits u (2*m+1) → 0<R.endMult u → ∀ r≤2*m+1,
    Mean.isumTo r (Mean.lambdaCoord m)+(area (fun i=>u (2*m-i)) r:Int) ≤ (area u r:Int)

theorem short_end_freq (hm : 2≤m) (R : SchurData m K) (L : LowDegreeLaws R) (t : Nat) (small : t≤2)
    (u : Shape) (part : partition u) (short : fits u (m+1)) (size : sizeIs u (triangular m-1+t)) :
    R.endMult u=freq (paths (m+1) (gamma m) t) u := by
  rw [end_square hm R _ part short size,L.branching _ _ _ _ part (gamma_partition m hm) short (fun r hr=>gamma_fits hm r (by omega))]
  apply sym_congr
  intro p hp
  obtain ⟨pt,st⟩ := (R.enumerates _ _).mp hp
  rcases short_partition _ pt st small with eq|eq
  · rw [eq,L.row_dimension,Nat.mul_one]
    have only := L.horizontal_pieri u (gamma m) t part (gamma_partition m hm)
    rcases (show R.lr (gamma m) (straightRow t) u=0 ∨ R.lr (gamma m) (straightRow t) u=1 by omega) with e|e <;> simp [e]
  · rw [eq,L.column_dimension,Nat.mul_one]
    have only := L.vertical_pieri u (gamma m) t part (gamma_partition m hm)
    rcases (show R.lr (gamma m) (straightCol t) u=0 ∨ R.lr (gamma m) (straightCol t) u=1 by omega) with e|e <;> simp [e]

private theorem positive_prefix (m : Nat) (hm : 2≤m) :
    Mean.isumTo m (Mean.lambdaCoord m)=(triangular m-1:Nat) := by
  have each (i : Nat) (hi : i<m) : Mean.lambdaCoord m i=(gamma m i:Int) := by
    simp only [Mean.lambdaCoord,gamma,if_neg (by omega : i≠2*m)]
    by_cases z : i=0 <;> simp [z] <;> omega
  have p (n : Nat) (hn : n≤m) : Mean.isumTo n (Mean.lambdaCoord m)=(area (gamma m) n:Int) := by
    induction n with
    | zero => rfl
    | succ n ih => simp [Mean.isumTo,area,ih (by omega),each n (by omega)]
  rw [p m (by omega),gamma_area m hm]

theorem long_end_zero (hm : 2≤m) (R : SchurData m K) (L : LowDegreeLaws R) (t : Nat) (small : t≤2)
    (u : Shape) (part : partition u) (fit : fits u (2*m+1)) (long : u (m+1) ≠ 0) (size : sizeIs u (triangular m-1+t)) :
    R.endMult u=0 := by
  by_cases z : R.endMult u=0
  · exact z
  · have dom := L.end_dominance u part fit (by omega) m (by omega)
    rw [positive_prefix m hm] at dom
    have prefix_bound := prefix_le_size u size (m+2)
    change area u m+u m+u (m+1)≤triangular m-1+t at prefix_bound
    have order := part.1 m
    have also : u (m+1) ≤ area (fun i=>u (2*m-i)) m := by
      have e : (m-1)+1=m := by omega
      calc u (m+1) ≤ area (fun i=>u (2*m-i)) (m-1)+u (m+1) := Nat.le_add_left _ _
           _ = area (fun i=>u (2*m-i)) ((m-1)+1) := by rw [area,show 2*m-(m-1)=m+1 by omega]
           _ = _ := by rw [e]
    omega

end MuThree.Affine.Band
