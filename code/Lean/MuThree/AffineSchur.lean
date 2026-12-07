import MuThree.AffineSkewShape

namespace MuThree.Affine.Band

def symSum (xs : List α) (f : α→Nat) := Parabolic.sumBy xs f

theorem sym_congr (xs : List α) {f g : α→Nat} (eq : ∀x∈xs,f x=g x) : symSum xs f=symSum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x+symSum xs f=g x+symSum xs g
    rw [eq x (by simp),ih (fun v hv=>eq _ (List.mem_cons_of_mem _ hv))]

theorem sym_mono (xs : List α) {f g : α→Nat} (eq : ∀x∈xs,f x≤g x) : symSum xs f≤symSum xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (eq x (by simp)) (ih (fun v hv=>eq _ (List.mem_cons_of_mem _ hv)))

theorem sum_has (xs : List α) (f : α→Nat) (x : α) (hx : x∈xs) : f x≤symSum xs f := by
  induction xs with
  | nil => simp at hx
  | cons v xs ih =>
    change _≤f v+symSum xs f
    rcases List.mem_cons.mp hx with e|h
    · subst v;omega
    · have := ih h;omega

theorem zero_sum (xs : List α) : symSum xs (fun _=>0)=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => change 0+symSum xs (fun _=>0)=0;rw [ih]

def distinctCoordinates (A B : Diagram) := ∀{r s j k}, A r j→B s k→r≠s ∧ j≠k
noncomputable def delta (p q : Shape) : Nat := by
  classical
  exact if p=q then 1 else 0

/-- Classical character and symmetric-function identities. Generic shape
arguments are retained in the LR, skew factorization, translation, rotated
straight diagram and Schur multiplication laws. No first-charge or band
estimate is an input. -/
structure SchurData (m : Nat) (K : Nat→Nat) where
  parts : Nat→List Shape
  parts_nodup : ∀d,(parts d).Nodup
  enumerates : ∀d p, p∈parts d ↔ partition p ∧ sizeIs p d
  lr : Shape→Shape→Shape→Nat
  skewCoeff : Diagram→Shape→Nat
  schurProduct : Diagram→Diagram→Shape→Nat
  skewLR : ∀ u l p, partition u → partition l → (∀r,l r≤u r) → skewCoeff (skew u l) p=lr l p u
  zeroLR : ∀ u l p r, u r<l r → lr l p u=0
  shift : ∀ A c p, skewCoeff (shifted A c) p=skewCoeff A p
  rotate : ∀ b N c, partition b → fits b N → (∀ r,b r≤c) → ∀p,
    skewCoeff (rotated b N c) p=delta b p
  disconnected_product : ∀ A B p, distinctCoordinates A B →
    skewCoeff (fun r j=>A r j ∨ B r j) p=schurProduct A B p
  schur_multiply : ∀ A B b u k t, partition b → partition u → sizeIs b k → sizeIs u (k+t) →
    (∀p,skewCoeff B p=delta b p) →
    schurProduct A B u=symSum (parts t) (fun tau=>skewCoeff A tau*lr b tau u)
  standardDegree : Shape→Nat
  regular_decomp : ∀ t,symSum (parts t) (fun p=>standardDegree p*standardDegree p)=Windows.factorial t
  band_standard_character : ∀ m' h, 2≤m' → 1≤h →
    ∃ ts : List (Box m' h→Nat), ts.Nodup ∧ (∀T,T∈ts ↔ Standard m' h T) ∧
      ts.length=symSum (parts (h*m')) (fun p=>lr (gamma m') p (bandOuter m' h)*standardDegree p)
  mult : Nat→Nat
  endMult : Shape→Nat
  determinant_twist : ∀u, partition u → fits u (2*m+1) →
    endMult u=lr (nearShape m) u (rectAdd u (2*m+1) (m-1))
  cauchy : ∀d,mult d=symSum (parts d) (fun u=>if u (2*m+1)=0 then endMult u else 0)
  invariant : Nat→Nat
  harmonic : ∀d,mult d=symSum (List.range (d+1)) (fun j=>K j*invariant (d-j))
  invariant_zero : invariant 0=1
  invariant_one : invariant 1=1
  invariant_two : 2≤2*m+1 → invariant 2=2
  invariant_bound : ∀t,invariant t≤(parts t).length

private theorem area_stable (u : Shape) (h : fits u n) (d : Nat) : area u (n+d)=area u n := by
  induction d with
  | zero => simp
  | succ d ih => simp [area,h (n+d) (by omega),ih]

theorem unique_size (u : Shape) (first : sizeIs u n) (second : sizeIs u d) : n=d := by
  obtain ⟨i,hi,ei⟩ := first;obtain ⟨j,hj,ej⟩ := second
  have a := area_stable u hi j;have b := area_stable u hj i
  rw [Nat.add_comm] at b;omega

theorem fit_from (u : Shape) (part : partition u) (zero : u n=0) : fits u n := by
  intro r hr
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hr
  induction d with
  | zero => simpa using zero
  | succ d ih =>
    have a := part.1 (n+d)
    change u (n+d+1)=0
    omega

theorem start_size (hm : 2≤m) : sizeIs (gamma m) (triangular m-1) :=
  ⟨m,gamma_fits hm,gamma_area m hm⟩

theorem band_size (hm : 2≤m) (h : Nat) : sizeIs (bandOuter m h) (triangular m-1+h*m) :=
  ⟨m,(by intro r hr;simp [bandOuter,show ¬r<m by omega]),band_area m h hm⟩

theorem end_square (hm : 2≤m) (R : SchurData m K) (u : Shape) (part : partition u) (short : fits u (m+1))
    (grade : sizeIs u ((triangular m-1)+t)) :
    R.endMult u=symSum (R.parts t) (fun tau=>R.lr (gamma m) tau u*R.lr (gamma m) tau u) := by
  have region : fits u (2*m+1) := fun r hr=>short r (by omega)
  let A := shifted (skew u (gamma m)) (m-1)
  let B := rotated (gamma m) (2*m+1) (m-1)
  have separate : distinctCoordinates A B := fun ha hb=>disconnected m hm u short ha hb
  have whole : fits (gamma m) (2*m+1) := fun r hr=>gamma_fits hm r (by omega)
  have rot := R.rotate (gamma m) (2*m+1) (m-1) (gamma_partition _ hm) whole (gamma_max hm)
  by_cases inside : ∀r,gamma m r≤u r
  · have starts := (shifted_contain m hm u).mpr inside
    rw [R.determinant_twist u part region,←R.skewLR _ _ _ (rect_partition _ part _ _) (near_partition m hm) starts,shape_separation m hm u short,R.disconnected_product A B u separate,
    R.schur_multiply A B (gamma m) u (triangular m-1) t (gamma_partition _ hm) part (start_size hm) grade rot]
    exact sym_congr _ (fun p _=>by rw [show R.skewCoeff A p=R.lr (gamma m) p u by dsimp [A];rw [R.shift,R.skewLR _ _ _ part (gamma_partition m hm) inside]])
  · have excluded : ¬∀r,nearShape m r≤rectAdd u (2*m+1) (m-1) r := fun h=>inside ((shifted_contain m hm u).mp h)
    obtain ⟨r,hr⟩ := Classical.not_forall.mp excluded
    obtain ⟨s,hs⟩ := Classical.not_forall.mp inside
    rw [R.determinant_twist u part region,R.zeroLR _ _ _ r (by omega)]
    have e (p : Shape) : R.lr (gamma m) p u*R.lr (gamma m) p u=0 := by rw [R.zeroLR _ _ _ s (by omega)]
    rw [sym_congr _ (fun p _=>e p),zero_sum]

theorem gamma_necessary (hm : 2≤m) (R : SchurData m K) (u : Shape) (part : partition u) (short : fits u (2*m+1))
    (nonzero : R.endMult u≠0) : ∀ r,gamma m r≤u r := by
  intro r
  by_cases ge : gamma m r≤u r
  · exact ge
  · have cap : r<m := by by_cases t : r<m;exact t;have := gamma_fits hm r (by omega);omega
    have less : rectAdd u (2*m+1) (m-1) r < nearShape m r := by
      simp [nearShape,rectAdd,show r<2*m+1 by omega,Mean.lambdaCoord,show r≠2*m by omega]
      unfold gamma at ge;by_cases z : r=0 <;> simp [z] at * <;> omega
    exact False.elim (nonzero ((R.determinant_twist u part short).trans (R.zeroLR _ _ _ r less)))

theorem size_mono (u v : Shape) (contain : ∀r,u r≤v r) (su : sizeIs u a) (sv : sizeIs v b) : a≤b := by
  obtain ⟨n,hn,en⟩ := su;obtain ⟨k,hk,ek⟩ := sv
  have mono (d : Nat) : area u d≤area v d := by
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih => exact Nat.add_le_add ih (contain d)
  have h := mono (n+k)
  rw [area_stable _ hn _,Nat.add_comm,area_stable _ hk _,en,ek] at h
  exact h

theorem below_first (hm : 2≤m) (R : SchurData m K) (j : Nat) (low : j<triangular m-1) : R.mult j=0 ∧ K j=0 := by
  have missing (u) (hu : u∈R.parts j) : (if u (2*m+1)=0 then R.endMult u else 0)=0 := by
    obtain ⟨part,size⟩ := (R.enumerates j u).mp hu
    split
    · rename_i z
      by_cases empty : R.endMult u=0
      · exact empty
      · have cant := size_mono _ _ (gamma_necessary hm R u part (fit_from u part z) empty) (start_size hm) size
        omega
    · rfl
  have zero : R.mult j=0 := by rw [R.cauchy,sym_congr _ missing,zero_sum]
  have v := sum_has (List.range (j+1)) (fun k=>K k*R.invariant (j-k)) j (by simp)
  rw [←R.harmonic,zero] at v
  simp [R.invariant_zero] at v
  exact ⟨zero,by omega⟩

end MuThree.Affine.Band
