import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic

/-! §4G.2. A finite reciprocal-square sieve, followed by reconstruction of
a squarefree integer from its actual set of prime factors. No density
theorem or asymptotic squarefree estimate is assumed. -/
noncomputable section
namespace MuThree.Application.Layered
open scoped BigOperators

private def term (j : ℕ) : ℚ := 1/((j:ℚ)+2)^2

private theorem partial_sum (n : ℕ) :
    (∑ j ∈ Finset.range n, term j) ≤ 13/20 := by
  have init : ∑ j ∈ Finset.range 9, term j ≤ (13/20 : ℚ)-1/10 := by norm_num [Finset.sum_range_succ,term]
  by_cases small : n≤9
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono small)
      (fun i _ _=>by unfold term; positivity)).trans (by linarith)
  · have tail (t : ℕ) : (∑j ∈ Finset.range (9+t), term j) ≤ (13/20:ℚ)-1/(10+t) := by
      induction t with
      | zero => simpa using init
      | succ t ih =>
        rw [show 9+(t+1)=9+t+1 by omega,Finset.sum_range_succ]
        have nonneg : (0:ℚ)≤t := by positivity
        have loss : term (9+t) ≤ 1/(10+(t:ℚ))-1/(11+(t:ℚ)) := by
          unfold term
          push_cast
          rw [show (9:ℚ)+t+2=11+t by ring]
          have a : (10+(t:ℚ))≠0 := by positivity
          have b : (11+(t:ℚ))≠0 := by positivity
          have e : 1/(10+(t:ℚ))-1/(11+t)=1/((10+t)*(11+t)) := by
            field_simp; ring
          rw [e]; apply one_div_le_one_div_of_le (by positivity); nlinarith
        push_cast
        rw [show (10:ℚ)+(t+1)=11+t by ring]
        linarith
    have h := tail (n-9)
    rw [show 9+(n-9)=n by omega] at h
    have : (0:ℚ)≤1/(10+((n-9:ℕ):ℚ)) := by positivity
    linarith

def survivors (L p : ℕ) : Finset ℕ := (Finset.range L).filter
  (fun i => ¬p∣i+1 ∧ Squarefree (i+1))

private def multiples (L a : ℕ) : Finset ℕ := (Finset.range L).filter (fun i=>a∣i+1)

theorem ten_survivors (L p : ℕ) (prime : p.Prime) :
    L ≤ 10*(survivors L p).card := by
  classical
  let J := (Finset.range (L+p)).erase (p-2)
  have p2 := prime.two_le
  let bad := (Finset.range L) \ survivors L p
  let squareBad := J.biUnion (fun j=>multiples L ((j+2)*(j+2)))
  have cover : bad ⊆ multiples L p ∪ squareBad := by
    intro i hi
    obtain ⟨range,notGood⟩ := Finset.mem_sdiff.mp hi
    by_cases div : p∣i+1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨range,div⟩)
    · have nsq : ¬Squarefree (i+1) := fun h=>notGood (Finset.mem_filter.mpr ⟨range,div,h⟩)
      rw [Nat.squarefree_iff_prime_squarefree] at nsq
      push_neg at nsq
      obtain ⟨q,hq,square⟩ := nsq
      have q2 := hq.two_le
      have qdiv : q∣i+1 := dvd_trans (dvd_mul_right q q) square
      have le := Nat.le_of_dvd (Nat.succ_pos i) qdiv
      have il := Finset.mem_range.mp range
      have ne : q≠p := fun h=>div (h ▸ qdiv)
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q-2,?_,?_⟩)
      · apply Finset.mem_erase.mpr; exact ⟨by omega,Finset.mem_range.mpr (by omega)⟩
      · exact Finset.mem_filter.mpr ⟨range,by rwa [show q-2+2=q by omega]⟩
  have natBound : bad.card ≤ L/p + ∑j ∈ J, L/((j+2)*(j+2)) := by
    calc
      _ ≤ (multiples L p ∪ squareBad).card := Finset.card_le_card cover
      _ ≤ (multiples L p).card+squareBad.card := Finset.card_union_le _ _
      _ ≤ (multiples L p).card+∑j ∈ J,(multiples L ((j+2)*(j+2))).card :=
        Nat.add_le_add_left Finset.card_biUnion_le _
      _ = _ := by simp [multiples,Nat.card_multiples]
  have realBound : (bad.card:ℚ) ≤ (L:ℚ)/p + L*(∑j∈J,term j) := by
    calc
      _ ≤ ((L/p:ℕ):ℚ) + ∑j∈J,((L/((j+2)*(j+2)):ℕ):ℚ) := by exact_mod_cast natBound
      _ ≤ (L:ℚ)/p + ∑j∈J,(L:ℚ)/(((j:ℚ)+2)^2) := by
        apply add_le_add Nat.cast_div_le (Finset.sum_le_sum fun j _ => ?_)
        simpa [pow_two] using (Nat.cast_div_le (α:=ℚ) (m:=L) (n:=(j+2)*(j+2)))
      _ = _ := by rw [Finset.mul_sum]; apply congrArg (fun x : ℚ => (L:ℚ)/p+x); apply Finset.sum_congr rfl; intro j _; unfold term; ring
  have erased : (∑j∈J,term j)+term (p-2)=∑j∈Finset.range (L+p),term j :=
    Finset.sum_erase_add _ _ (Finset.mem_range.mpr (by omega))
  have evalP : term (p-2) = 1/(p:ℚ)^2 := by
    unfold term; congr 2; exact_mod_cast (show p-2+2=p by omega)
  rw [evalP] at erased
  have sieve := partial_sum (L+p)
  have pp : (0:ℚ)<p := by exact_mod_cast prime.pos
  have loss : 1/(p:ℚ) - 1/(p:ℚ)^2 ≤ 1/4 := by
    calc
      1/(p:ℚ)-1/(p:ℚ)^2=((p:ℚ)-1)/(p:ℚ)^2 := by field_simp; ring
      _ ≤ 1/4 := (div_le_div_iff₀ (sq_pos_of_pos pp) (by norm_num)).mpr
        (by nlinarith [sq_nonneg ((p:ℚ)-2)])
  have cap : 1/(p:ℚ)+(∑j∈J,term j)≤9/10 := by linarith
  have limit := mul_le_mul_of_nonneg_left cap (by positivity : (0:ℚ)≤L)
  have sum : bad.card + (survivors L p).card=L := by
    simpa [bad] using Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ (Finset.range L))
  have sumQ : (bad.card:ℚ) + (survivors L p).card=L := by exact_mod_cast sum
  have final : (L:ℚ)≤10*(survivors L p).card := by
    rw [mul_add] at limit; rw [div_eq_mul_inv] at realBound; rw [one_div] at limit
    linarith
  exact_mod_cast final

theorem recover {n m : ℕ} (a : Squarefree n) (b : Squarefree m)
    (same : ∀p, p.Prime → (p∣n ↔ p∣m)) : n=m := by
  have h : n.primeFactors=m.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors,a.ne_zero,b.ne_zero,ne_eq,not_false_eq_true,and_true]
    exact and_congr_right (fun prime=>same p prime)
  rw [←Nat.prod_primeFactors_of_squarefree a,h,Nat.prod_primeFactors_of_squarefree b]

/-- The multiplicities at different primes distinguish the specific strata.
The finite set of indices belongs to one fixed upper variety. -/
theorem distinct_constituents {Stratum : Type} [DecidableEq Stratum] (M p : ℕ)
    (prime : p.Prime) (ok : p≤M) (z : ℕ→Stratum) (mult : ℕ→Stratum→ℕ)
    (ind : ∀n,2≤n → n≤M → ∀q, q.Prime → mult q (z n)=if q∣n then 1 else 0) :
    ∃ S : Finset Stratum, M/p≤10*S.card ∧ ∀s∈S,mult p s=1 := by
  let L := M/p
  let f := fun i=>z (p*(i+1))
  have info {i} (hi : i ∈ survivors L p) : p*(i+1)≤M ∧ 2≤p*(i+1) ∧ Squarefree (p*(i+1)) := by
    obtain ⟨lt,nodiv,sq⟩ := Finset.mem_filter.mp hi
    have bound : i+1≤M/p := Finset.mem_range.mp lt
    exact ⟨by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le prime.pos).mp bound,
      le_trans prime.two_le (by simpa using Nat.mul_le_mul_left p (Nat.succ_le_succ (Nat.zero_le i))),
      (Nat.squarefree_mul (prime.coprime_iff_not_dvd.mpr nodiv)).mpr ⟨prime.squarefree,sq⟩⟩
  refine ⟨(survivors L p).image f,?_,?_⟩
  · have inject : Set.InjOn f (survivors L p) := by
      intro i hi j hj eq
      obtain ⟨iM,ip,si⟩ := info hi
      obtain ⟨jM,jp,sj⟩ := info hj
      apply Nat.succ_injective
      apply Nat.eq_of_mul_eq_mul_left prime.pos
      apply recover si sj
      intro q hq
      have left := ind _ ip iM q hq
      have right := ind _ jp jM q hq
      rw [←show z (p*(i+1))=z (p*(j+1)) from eq,left] at right
      by_cases a : q∣p*(i+1) <;> by_cases b : q∣p*(j+1) <;> simp_all
    rw [Finset.card_image_of_injOn inject]; exact ten_survivors _ _ prime
  · intro s hs
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨iM,ip,_⟩ := info hi
    simp [f,ind _ ip iM _ prime]

end MuThree.Application.Layered

namespace MuThree.Application.Layered

/-- Vilonen–Williamson, Theorem 2.1. The local system on each Bruhat
cell has rank one, so each modular multiplicity is bounded by the
characteristic-cycle multiplicity on its conormal closure. -/
structure Cycles (Stratum Component : Type) (mult : ℕ→Stratum→ℕ) where
  closure : Stratum → Component
  /-- The base projection recovers the support of a conormal closure. -/
  base : Component → Stratum
  dense (s) : base (closure s)=s
  multiplicity : Component → ℕ
  bound (p : ℕ) (hp : p.Prime) (s) : mult p s ≤ multiplicity (closure s)

theorem many_components {Stratum Component : Type} [DecidableEq Stratum] [DecidableEq Component]
    (k : ℕ) (hk : 8≤k) (z : ℕ→Stratum) (mult : ℕ→Stratum→ℕ) (C : Cycles Stratum Component mult)
    (indicator : ∀ n, 2≤n → n≤2^(k/4)+1 → ∀ q, q.Prime → mult q (z n) = if q∣n then 1 else 0) :
    ∃ S : Finset Component, (2:ℝ)^((k:ℝ)/4)≤40*S.card ∧ ∀ c∈S,0<C.multiplicity c := by
  have lower : 1 ≤ (2:ℕ)^(k/4) := Nat.one_le_pow _ _ (by decide)
  obtain ⟨A,large,visible⟩ := distinct_constituents (2^(k/4)+1) 2 Nat.prime_two
    (by omega) z mult indicator
  refine ⟨A.image C.closure,?_,?_⟩
  · have inj : Function.Injective C.closure := Function.LeftInverse.injective C.dense
    rw [Finset.card_image_of_injective _ inj]
    have level : 2^(k/4)≤20*A.card := by omega
    have rad : (k:ℝ)/4≤((k/4:ℕ):ℝ)+1 := by
      have h : k≤(k/4+1)*4 := by omega
      have cast : (k:ℝ)≤(((k/4:ℕ):ℝ)+1)*4 := by exact_mod_cast h
      linarith
    calc
      (2:ℝ)^((k:ℝ)/4) ≤ (2:ℝ)^(((k/4:ℕ):ℝ)+1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) rad
      _ = 2*((2^(k/4):ℕ):ℝ) := by rw [Real.rpow_add (by norm_num)]; simp [mul_comm]
      _ ≤ _ := by exact_mod_cast (show 2*2^(k/4) ≤ 40*A.card by omega)
  · intro c h
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp h
    have le := C.bound 2 Nat.prime_two s
    rw [visible s hs] at le
    omega

end MuThree.Application.Layered
