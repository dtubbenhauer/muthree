import Applications.SchubertLocal
import Applications.FlagMultiplicity
import Applications.LayeredMain

/-! Remarks 4D.3 and 4G (lines 1598–1613 and 1937–1950). Positivity in
the Temperley--Lieb quotient detects every ordinary coefficient at a fully
commutative lower label, also when the upper permutation contains a braid. -/
noncomputable section
namespace MuThree.Application.FlagTwoRows
open PermutationRank SchubertLocal FlagMultiplicity
open scoped BigOperators

def Avoids {D : ℕ} (w : Perm D) : Prop :=
  ∀ i j k : Fin D,i<j → j<k → ¬(w k<w j ∧ w j<w i)

def NoIncreasingTriple {D : ℕ} (w : Perm D) : Prop :=
  ∀ i j k : Fin D,i<j → j<k → ¬(w i<w j ∧ w j<w k)

inductive Piece (D : ℕ) where
  | simple (s : Letter D)
  | braid (s t : Letter D) (adjacent : s.val.2=t.val.1 ∨ t.val.2=s.val.1)

def letters {D} : Piece D → Word D
  | .simple s => [s]
  | .braid s t _ => [s,t,s]

private theorem flatten_simple {D} (q : Word D) : (q.map Piece.simple).flatMap letters=q := by
  induction q with
  | nil => rfl
  | cons a as ih => simp [List.map_cons,List.flatMap_cons,letters,ih]

def polynomial {A P : Type} [AddCommMonoid A] (shift : ℤ → A →+ A)
    (basis : P → A) (f : Laurent) (w : P) : A := f.sum fun d n=>n • (shift d) (basis w)

/-- The projection and ordinary diagram basis of Green--Losonczy (1999,
Theorem 3.6 and 2001, Theorem 2.2.3/Corollary 3.1.2), and the positive
character, product and unshifted leading term of Jensen--Williamson
Proposition 4.2. The reduced-word dichotomy is the fully-commutative
criterion in type A. Smooth simple and A₂-longest factors have the same
ordinary and modular character. No modular diagram coefficient is supplied. -/
structure Laws (D : ℕ) (H T : Type) [Ring H] [Ring T] where
  ordinary : Perm D → H
  modular : Perm D → H
  coef : Perm D → Perm D → Laurent
  diag (w) : coef w w 0=1
  shift : ℤ → H →+ H
  expansion (w) : modular w=∑u,polynomial shift ordinary (coef w u) u
  projection : H →+* T
  read : Perm D → ℤ → T →+ ℤ
  ordinaryDiagram (x w) (hx:Avoids x) (d t : ℤ) :
    read x d (projection (shift t (ordinary w)))=if x=w ∧ d=t then 1 else 0
  reduced (w : Perm D) : ∃ q : Word D,Reduced w q
  contains (w : Perm D) (hw : ¬Avoids w) : ∃ pre suf : Word D,∃s t : Letter D,
    ∃_h : s.val.2=t.val.1 ∨ t.val.2=s.val.1,Reduced w (pre++[s,t,s]++suf)
  monomial (w) (hw : Avoids w) (q) (red : Reduced w q) :
    projection ((q.map (fun s=>ordinary (permutation [s]))).prod)=projection (ordinary w)
  kills (s t : Letter D) (adj : s.val.2=t.val.1 ∨ t.val.2=s.val.1) :
    projection (ordinary (permutation [s,t,s]))=0
  shiftZero (w) : shift 0 (ordinary w)=ordinary w
  /-- Length-additive product of smooth rank-one and rank-two factors,
  counted in the split Grothendieck group; its complementary summands
  have a positive ordinary expansion (JW17, Prop. 4.2(3),(6)). -/
  product (parts : List (Piece D)) (w : Perm D) (red : Reduced w (parts.flatMap letters)) :
    ∃ a : Perm D→Laurent,
    (parts.map (fun p=>ordinary (permutation (letters p)))).prod =
      modular w+∑u,polynomial shift ordinary (a u) u

variable {D : ℕ} {H T : Type} [Ring H] [Ring T] (L : Laws D H T)

private theorem ordinary_sum (x : Perm D) (hx : Avoids x) (d : ℤ) (a : Perm D→Laurent) :
    L.read x d (L.projection (∑u,polynomial L.shift L.ordinary (a u) u))=(a x d : ℤ) := by
  classical
  simp only [map_sum,polynomial,Finsupp.sum,map_nsmul,L.ordinaryDiagram _ _ hx]
  rw [Finset.sum_eq_single x]
  · simp only [true_and,nsmul_eq_mul]
    by_cases h : d∈(a x).support
    · rw [Finset.sum_eq_single d]
      · simp
      · intro b _ hb
        rw [if_neg (Ne.symm hb)];simp
      · simp [h]
    · rw [Finsupp.notMem_support_iff.mp h]
      push_cast
      apply Finset.sum_eq_zero
      intro b hb
      rw [if_neg (by rintro rfl;exact h hb)]
      simp
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro e _
    simp [Ne.symm hb]
  · simp

/-- The full Laurent polynomial (every degree and every characteristic) for
an arbitrary upper and an actual 321-avoiding lower permutation. -/
theorem threshold (w x : Perm D) (hx : Avoids x) : L.coef w x=if w=x then FlagMultiplicity.one else 0 := by
  classical
  have image (d : ℤ) : L.read x d (L.projection (L.modular w))=(L.coef w x d:ℤ) := by
    rw [L.expansion,ordinary_sum L _ hx]
  have le (d : ℤ) (parts : List (Piece D)) (h : Reduced w (parts.flatMap letters)) :
      (L.coef w x d:ℤ)≤L.read x d (L.projection ((parts.map fun s=>L.ordinary (permutation (letters s))).prod)) := by
    obtain ⟨a,eqn⟩:=L.product parts w h
    rw [eqn,map_add,map_add,image,ordinary_sum L _ hx]
    omega
  by_cases hw : Avoids w
  · obtain ⟨q,r⟩:=L.reduced w
    have qr : (q.map Piece.simple).flatMap letters=q := flatten_simple q
    ext d
    have lim := le d (q.map Piece.simple) (by rwa [qr])
    have ordinary : L.read x d (L.projection (L.ordinary w))=if x=w ∧ d=0 then 1 else 0 := by
      rw [←L.ordinaryDiagram _ _ hx, L.shiftZero]
    simp only [List.map_map,Function.comp_def,letters,L.monomial w hw q r,ordinary] at lim
    by_cases same : w=x
    · subst w
      by_cases z : d=0
      · subst d;simp only [ite_true,FlagMultiplicity.one,Finsupp.single_eq_same,L.diag]
      · simp only [ite_true,FlagMultiplicity.one,Finsupp.single_apply,if_neg (Ne.symm z)]
        simp [z] at lim;omega
    · simp [same]
      simp [Ne.symm same] at lim;omega
  · obtain ⟨a,b,s,t,adj,r⟩:=L.contains w hw
    let parts:=a.map Piece.simple++[Piece.braid s t adj]++b.map Piece.simple
    have red : parts.flatMap letters=a++[s,t,s]++b := by simp [parts,flatten_simple,letters]
    have zero : L.projection ((parts.map fun h=>L.ordinary (permutation (letters h))).prod)=0 := by
      simp [parts,letters,L.kills s t adj]
    have different : w≠x := fun e=>hw (e ▸ hx)
    ext d
    have lim := le d parts (by rwa [red])
    rw [zero,map_zero] at lim
    simp [different];omega

/-- Reversing positions after inversion changes an increasing triple in U
into a decreasing triple in the lower Hecke label and conversely. -/
theorem dual_avoids {u : Perm D} (noThree : NoIncreasingTriple u) : Avoids (Layered.dual u) := by
  intro i j k ij jk desc
  change u.symm (Fin.rev k)<u.symm (Fin.rev j) ∧ u.symm (Fin.rev j)<u.symm (Fin.rev i) at desc
  apply noThree _ _ _ desc.1 desc.2
  simp only [Equiv.apply_symm_apply,Fin.rev_lt_rev]
  exact ⟨jk,ij⟩

/-- Inverting AR's label operation gives the lower Hecke permutation
w₀U⁻¹. The order of these factors is important for labelling an arbitrary
fixed IC upper stratum. -/
def inverseDual (u : Perm D) : Perm D := u.symm.trans Fin.revPerm

theorem dual_inverseDual (u : Perm D) : Layered.dual (inverseDual u)=u := by
  apply Equiv.ext
  intro i
  simp [Layered.dual,inverseDual]

theorem inverseDual_avoids {u : Perm D} (noThree : NoIncreasingTriple u) : Avoids (inverseDual u) := by
  intro i j k ij jk desc
  change Fin.rev (u.symm k)<Fin.rev (u.symm j) ∧ Fin.rev (u.symm j)<Fin.rev (u.symm i) at desc
  simp only [Fin.rev_lt_rev] at desc
  exact noThree _ _ _ desc.2 desc.1 (by simpa using And.intro ij jk)

/-- The entire reduction of an IC at an upper permutation with no
increasing triple is simple. The statement is in the integral IC
decomposition coordinates used for the common Schubert variety. -/
theorem simple_reduction (I : ∀n,Layered.ICData n) (A : ∀n,James.Coordinates n)
    (ar : Layered.AcharRiche I A) (p : ℕ) (hp : p.Prime)
    (spec : ∀x w : Perm D,(A D).change p x w=weight (L.coef w x))
    (u v : Perm D) (noThree : NoIncreasingTriple u) :
    (I D).decomposition p v u=if u=v then 1 else 0 := by
  classical
  have eqn:=ar D (inverseDual u) (inverseDual v) p hp
  rw [dual_inverseDual,dual_inverseDual,spec,threshold L _ _ (inverseDual_avoids noThree)] at eqn
  have same : inverseDual v=inverseDual u ↔ u=v := by
    constructor
    · intro h
      simpa only [dual_inverseDual] using (congrArg Layered.dual h).symm
    · rintro rfl;rfl
  by_cases h:u=v
  · rw [if_pos (same.mpr h)] at eqn
    have oneWeight : weight FlagMultiplicity.one=1 := by
      change (Finsupp.single (0:ℤ) (1:ℕ)).sum (fun _ k=>k)=1
      rw [Finsupp.sum_single_index] <;> rfl
    rwa [oneWeight,←if_pos h (t:=1) (e:=0)] at eqn
  · rw [if_neg (fun e=>h (same.mp e))] at eqn
    simpa [h,weight] using eqn

end MuThree.Application.FlagTwoRows
