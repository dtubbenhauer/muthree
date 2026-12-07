import MuThree.AffineBandCount
import MuThree.AffineMean

namespace MuThree.Affine.Band

abbrev Shape := Nat→Nat
abbrev Diagram := Nat→Nat→Prop

def area (s : Shape) : Nat→Nat
  | 0 => 0
  | r+1 => area s r+s r

def partition (s : Shape) := (∀r,s (r+1)≤s r) ∧ ∃L, ∀r, L≤r → s r=0

def fits (s : Shape) (n : Nat) := ∀r,n≤r → s r=0
def sizeIs (s : Shape) (d : Nat) := ∃n, fits s n ∧ area s n=d
def diagram (s : Shape) : Diagram := fun r c=>c<s r
def skew (u l : Shape) : Diagram := fun r c=>l r≤c ∧ c<u r
def shifted (A : Diagram) (c : Nat) : Diagram := fun r j=>c≤j ∧ A r (j-c)
def rotated (s : Shape) (N c : Nat) : Diagram :=
  fun r j=>r<N ∧ j<c ∧ (c-1-j)<s (N-1-r)

def rectAdd (u : Shape) (N c : Nat) : Shape := fun r=>if r<N then u r+c else 0
def nearShape (m : Nat) : Shape := fun r=>
  if r<2*m+1 then (Mean.lambdaCoord m r + ((m-1:Nat):Int)).toNat else 0
def bandOuter (m h : Nat) : Shape := fun r=>if r<m then gamma m r+h else 0

theorem gamma_partition (m : Nat) (hm : 2≤m) : partition (gamma m) := by
  refine ⟨?_,m,?_⟩
  · intro r;dsimp [gamma];split <;> omega
  · intro r h;simp [gamma,show r≠0 by omega];omega

theorem outer_partition (m h : Nat) (hm : 2≤m) : partition (bandOuter m h) := by
  refine ⟨?_,m,?_⟩
  · intro r;have a := (gamma_partition m hm).1 r
    by_cases h1 : r+1<m <;> by_cases h2 : r<m <;> simp [bandOuter,h1,h2] <;> omega
  · intro r hr;simp [bandOuter,show ¬r<m by omega]

theorem gamma_fits (hm : 2≤m) : fits (gamma m) m := by
  intro r hr;simp [gamma,show r≠0 by omega];omega

theorem gamma_max (hm : 2≤m) (r : Nat) : gamma m r≤m-1 := by unfold gamma;split <;> omega

theorem gamma_area (m : Nat) (hm : 2≤m) : area (gamma m) m=triangular m-1 := by
  have step (r : Nat) (hr : 1≤r) (sm : r≤m) :
      2*(area (gamma m) r +1) + r*(r-1) = 2*r*m := by
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases z : r=0
      · subst r;simp [area,gamma];omega
      · have p := ih (by omega) (by omega)
        have t : m-r+r=m := Nat.sub_add_cancel (by omega)
        have q : r-1+1=r := Nat.sub_add_cancel (by omega)
        simp only [area,gamma,if_neg z,Nat.add_sub_cancel]
        let a := area (gamma m) r
        change 2*(a+1)+r*(r-1)=2*r*m at p
        change 2*(a+(m-r)+1)+(r+1)*r=2*(r+1)*m
        have sq : r*r=r*(r-1)+r := by calc r*r=r*((r-1)+1) := by rw [q]
                                           _ = _ := by grind
        simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at sq ⊢;omega
  have a := step m (by omega) (by omega)
  have tri (n : Nat) : 2*triangular n=n*(n+1) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [triangular];grind
  have b := tri m
  have sq : m*(m+1) = m*(m-1)+2*m := by rw [show m+1=m-1+2 by omega,Nat.mul_add];omega
  have sq2 : m*m=m*(m-1)+m := by calc m*m=m*(m-1+1) := by rw [Nat.sub_add_cancel (by omega)]
                                     _ = _ := by grind
  have e : 2*m*m=2*(m*m) := by grind
  omega

theorem band_area (m h : Nat) (hm : 2≤m) : area (bandOuter m h) m=triangular m-1+h*m := by
  have aux (n : Nat) (hn : n≤m) : area (bandOuter m h) n=area (gamma m) n+h*n := by
    induction n with
    | zero => simp [area]
    | succ n ih => simp [area,bandOuter,show n<m by omega,ih (by omega),Nat.mul_add];omega
  rw [aux m (Nat.le_refl _),gamma_area m hm]

theorem skew_band_boxes (_hm : 2≤m) (r c : Nat) :
    skew (bandOuter m h) (gamma m) r c ↔ r<m ∧ gamma m r≤c ∧ c<gamma m r+h := by
  simp [skew,bandOuter];split <;> omega

theorem shape_separation (m : Nat) (hm : 2≤m) (u : Shape) (short : fits u (m+1)) :
    skew (rectAdd u (2*m+1) (m-1)) (nearShape m) =
      (fun r j=>shifted (skew u (gamma m)) (m-1) r j ∨ rotated (gamma m) (2*m+1) (m-1) r j) := by
  funext r j
  apply propext
  simp only [skew,rectAdd,nearShape,Mean.lambdaCoord,shifted,rotated,gamma]
  by_cases top : r≤m
  · have rn : r<2*m+1 := by omega
    have right : 2*m+1-1-r≠0 := by omega
    have tr : r≠2*m := by omega
    simp only [if_pos rn,if_neg right,if_neg tr]
    by_cases z : r=0 <;> simp [z] <;> omega
  · have zero := short r (by omega)
    simp only [zero,Nat.zero_add,show r≠0 by omega,if_false]
    by_cases inRange : r<2*m+1 <;> by_cases endRow : r=2*m <;>
      simp [inRange,endRow] <;> (repeat' split) <;> omega

/-- The factors use disjoint rows and disjoint columns, including the
possible middle extension row at index m. -/
theorem disconnected (m : Nat) (hm : 2≤m) (u : Shape) (short : fits u (m+1))
    {r s j k : Nat} (h : shifted (skew u (gamma m)) (m-1) r j)
    (g : rotated (gamma m) (2*m+1) (m-1) s k) : r≠s ∧ j≠k := by
  obtain ⟨hc,_,hu⟩ := h
  obtain ⟨hs,hk,hg⟩ := g
  have rlow : r≤m := by
    by_cases b : r≤m
    · exact b
    · have := short r (by omega);omega
  have shigh : m<s := by
    by_cases e : m<s
    · exact e
    · have := gamma_fits hm (2*m+1-1-s) (by omega);omega
  omega

theorem shifted_contain (m : Nat) (hm : 2≤m) (u : Shape) :
    (∀r,nearShape m r≤rectAdd u (2*m+1) (m-1) r) ↔ (∀r,gamma m r≤u r) := by
  constructor
  · intro H r
    by_cases b : r<m
    · have e := H r
      simp only [nearShape,rectAdd,if_pos (by omega : r<2*m+1),Mean.lambdaCoord,
        if_neg (by omega : r≠2*m)] at e
      by_cases z : r=0 <;> simp [gamma,z] at * <;> omega
    · rw [gamma_fits hm r (by omega)];omega
  · intro H r
    have e := H r
    simp only [nearShape,rectAdd,Mean.lambdaCoord]
    by_cases b : r<2*m+1 <;> by_cases z : r=0 <;> by_cases t : r=2*m <;>
      simp [b,z,t,gamma] at * <;> omega

theorem rect_partition (u : Shape) (p : partition u) (N c : Nat) : partition (rectAdd u N c) := by
  refine ⟨?_,N,?_⟩
  · intro r
    have dec := p.1 r
    by_cases h : r+1<N <;> by_cases k : r<N <;> simp [rectAdd,h,k] <;> omega
  · intro r hr;simp [rectAdd,show ¬r<N by omega]

theorem near_row (m : Nat) (hm : 2≤m) (r : Nat) :
    nearShape m r=if r=0 then 2*m-2 else 2*m-1-r := by
  by_cases z : r=0
  · subst r;simp [nearShape,Mean.lambdaCoord,show 0≠2*m by omega];omega
  · by_cases b : r<2*m+1
    · by_cases a : r=2*m
      · simp only [nearShape,if_pos b,Mean.lambdaCoord,if_neg z,if_pos a];omega
      · simp only [nearShape,if_pos b,Mean.lambdaCoord,if_neg z,if_neg a];omega
    · simp [nearShape,z,b];omega

theorem near_partition (m : Nat) (hm : 2≤m) : partition (nearShape m) := by
  refine ⟨?_,2*m+1,?_⟩
  · intro r;rw [near_row m hm,near_row m hm];simp;split <;> omega
  · intro r hr;simp [nearShape,show ¬r<2*m+1 by omega]

end MuThree.Affine.Band
