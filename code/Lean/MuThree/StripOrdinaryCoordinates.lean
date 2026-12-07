import MuThree.StripMinimal
import MuThree.StripMassCount

/-! The ordinary KL interpretation of the complete set of balanced standard
coordinates, including incomparable pairs and the diagonal. The finite list
of lower indices represents every minimum of the right parabolic exactly once. -/
namespace MuThree.Strip.Minimal
open WebMu WebMu.Laurent WebMu.Revised WebMu.Revised.Algebra WebMu.Revised.Bar
open WebMu.Revised.Family WebMu.Revised.WebCanonical

/-- The parabolic KL polynomial is in Z[q]. This property is only needed
because the companion interface stores polynomials as Laurent lists. -/
def PolynomialParabolic (K : KLReferences) : Prop :=
  ∀ n x y d, d<0 → coeff (K.parabolic n x y) d=0

private theorem even_delta (p : Laurent) (k : Int) :
    coeff (substituteKL (2*k) p) (-1)=0 := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rcases t with ⟨i,a⟩
    simpa [substituteKL,coeff,show 2*i-2*k≠ -1 by omega] using ih

/-- No rank-to-length assumption is necessary. Where the length difference
is nonpositive, a linear term would require a negative power of q. -/
theorem all_ordinary_linear (R : BarReferences) (A : AtomicCoordinates R)
    (W : WebCanonical.References R A.toCoordinateReferences) (K : KLReferences)
    (F : TensorKL R A W K) (T : Variation.TriangularFKK R A W)
    (P : RightParabolicTerms K) (H : PolynomialParabolic K) (n : Nat) (s : Signs)
    (hs : s=positive (3*n)) (a c : Family.Word) (aw cw : TensorWord s)
    (e₁ : aw.val=encodeLetters a) (e₂ : cw.val=encodeLetters c)
    (ha : Balanced a n) (hc : Balanced c n) (dom : Dominant c) :
    ordinaryMu K (permutation a) (permutation c)=coefficient ((W.characterization s).canonical cw aw) (-1) := by
  classical
  by_cases le : RankLe (permutation a) (permutation c)
  · rw [F.dictionary n s hs a c aw cw e₁ e₂ ha hc dom le]
    by_cases g : coxeterLength (permutation a)<coxeterLength (permutation c)
    · exact linear_any_strict_gap K P n a c ha hc le g
    let d := (coxeterLength (permutation c):Int)-coxeterLength (permutation a)
    have small : d≤0 := by dsimp [d]; omega
    have odd : ¬ ((coxeterLength (permutation c)-coxeterLength (permutation a))%2=1) := by omega
    have zeroMu : ordinaryMu K (permutation a) (permutation c)=0 := by simp [ordinaryMu,odd]
    rw [zeroMu]
    change 0=coeff (substituteKL d _) (-1)
    by_cases parity : d%2=0
    · have even : d=2*(d/2) := by omega
      conv => rhs; lhs; arg 1; rw [even]
      exact (even_delta _ _).symm
    · rw [substituteKL_coefficient _ d (d/2) (by omega),H n _ _ _ (by omega)]
  · rw [T.incomparable n s hs a c aw cw e₁ e₂ ha hc dom le]
    exact ordinaryMu_zero_outside_strict_order K _ _ (fun h => le h.1)

def balancedWords (n : Nat) : List Family.Word :=
  ((completeWords (3*n)).map (List.map decodeLetter)).filter
    (fun w => count .A w=n && count .B w=n && count .C w=n)

def minima (n : Nat) := (balancedWords n).map permutation

theorem balanced_mem (n : Nat) (w : Family.Word) : w∈balancedWords n ↔ Balanced w n := by
  constructor
  · intro hw t
    obtain ⟨_,counts⟩ := List.mem_filter.mp hw
    simp only [Bool.and_eq_true,decide_eq_true_eq] at counts
    cases t <;> simp_all
  · intro h
    apply List.mem_filter.mpr
    constructor
    · apply List.mem_map.mpr
      refine ⟨encodeLetters w,(completeWords_mem _ _).mpr ((Bar.validWord_iff _ _).mpr ⟨?_,?_⟩),?_⟩
      · have ht := total_counts w; rw [h,h,h] at ht
        simp [encodeLetters]; omega
      · intro x hx; obtain ⟨t,_,rfl⟩:=List.mem_map.mp hx; cases t <;> decide
      · exact decode_encodeLetters w
    · simp only [Bool.and_eq_true,decide_eq_true_eq]; exact ⟨⟨h .A,h .B⟩,h .C⟩

theorem balanced_nodup (n : Nat) : (balancedWords n).Nodup := by
  apply List.Pairwise.filter
  apply List.pairwise_map.mpr
  apply (completeWords_nodup _).imp_of_mem
  intro u v hu hv ne e
  apply ne
  have un := ((Bar.validWord_iff _ _).mp ((completeWords_mem _ _).mp hu)).2
  have vn := ((Bar.validWord_iff _ _).mp ((completeWords_mem _ _).mp hv)).2
  exact (Variation.recode u un).symm.trans ((congrArg encodeLetters e).trans (Variation.recode v vn))

theorem minimum_mem (n : Nat) (x : List Nat) : x∈minima n ↔ Minimum n x := by
  constructor
  · intro h; obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    exact minimum_of_balanced n w ((balanced_mem _ _).mp hw)
  · intro h; obtain ⟨w,hw,e⟩ := exists_balanced n x h
    exact List.mem_map.mpr ⟨w,(balanced_mem _ _).mpr hw,e⟩

theorem minima_nodup (n : Nat) : (minima n).Nodup := by
  apply List.pairwise_map.mpr
  apply (balanced_nodup n).imp_of_mem
  intro u v hu hv ne e; exact ne (balanced_injective n u v
    ((balanced_mem n u).mp hu) ((balanced_mem n v).mp hv) e)

private theorem count_sum (xs : List Int) (h : ∀ z∈xs,z=0 ∨ z=1) :
    ((xs.count 1:Nat):Int)=xs.sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have tail := ih (fun z hz => h z (by simp [hz]))
    rcases h a (by simp) with rfl|rfl <;> simp [tail] <;> omega

/-- The general moment implication on the real permutation indexing set.
Both inputs are stated as word sums, so each must still be established for
any proposed family of upper labels. -/
theorem distribution_of_moments (K : KLReferences) (n : Nat) (y : List Nat) (val : Family.Word→Int)
    (hval : ∀ w∈balancedWords n, val w=ordinaryMu K (permutation w) y) (N : Int)
    (first : ((balancedWords n).map val).sum=N)
    (second : ((balancedWords n).map (fun w => val w*val w)).sum=N) :
    (∀ x, Minimum n x → ordinaryMu K x y=0 ∨ ordinaryMu K x y=1) ∧
    (((minima n).map (fun x => ordinaryMu K x y)).count 1:Int)=N ∧
    ((minima n).map (fun x => ordinaryMu K x y*ordinaryMu K x y)).sum=N := by
  let xs := (balancedWords n).map val
  have he : (xs.map (fun z => z*z)).sum=xs.sum := by simpa [xs,List.map_map,Function.comp_def,first] using second
  have h01 := StripMass.zero_one_of_equal_moments xs he
  have mapEq : (minima n).map (fun x => ordinaryMu K x y)=xs := by
    simp only [minima,List.map_map,Function.comp_def,xs]; apply List.map_congr_left; exact fun w hw => (hval w hw).symm
  constructor
  · intro x hx; apply h01; rw [←mapEq]; exact List.mem_map_of_mem ((minimum_mem n x).mpr hx)
  rw [mapEq,count_sum xs h01,first]
  refine ⟨rfl,?_⟩
  simpa only [minima,List.map_map,Function.comp_def] using
    ((congrArg List.sum (List.map_congr_left (l:=balancedWords n) (fun w hw =>
      congrArg (fun z => z*z) (hval w hw).symm))).trans second)

end MuThree.Strip.Minimal
