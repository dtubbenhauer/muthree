import Applications.SchubertLocal
import Applications.PermutationRank
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! The top summand for *every* reduced word in 4F.2. Over ℤ_p
JMW Proposition 4.11 and Krull--Schmidt decompose the Bott--Samelson
pushforward into shifts of parity sheaves supported in its image. On
the dense cell the resolution is an isomorphism. Taking ordinary
stalk cohomology at a point counts exactly one unshifted top summand;
its two maps are then constructed in the integral category. -/
noncomputable section
namespace MuThree.Application.FlagReducedWords
open CategoryTheory Limits SchubertLocal PermutationRank
variable {D p : ℕ} [Fact p.Prime] {C : Type} [Category.{0} C] [Preadditive C] [HasFiniteBiproducts C]
abbrev O (p : ℕ) [Fact p.Prime] := ℤ_[p]

/-- The parity decomposition on X_w for the given word. The support of
each summand lies inside X_w because the proper map has image X_w. -/
structure Decomposition (shifted : Perm D → ℤ → C) (w : Perm D) (Y : C) where
  n : ℕ
  label : Fin n→Perm D
  shift : Fin n→ℤ
  support (i) : Bruhat (label i) w
  sumIso : Y ≅ ⨁fun i=>shifted (label i) (shift i)

/-- The only Bott--Samelson datum on the open cell is its normalized
rank-one stalk. Neither a top summand nor either of its maps is supplied. -/
structure Geometry (D p : ℕ) [Fact p.Prime] (C : Type) [Category.{0} C] [Preadditive C] [HasFiniteBiproducts C] where
  shifted : Perm D→ℤ→C
  bott : Word D→C
  costalk : Perm D→ℤ→C⥤ModuleCat.{0} (O p)
  stalk : Perm D→ℤ→C⥤ModuleCat.{0} (O p)
  [add (w) (d) : (stalk w d).Additive]
  naturalMap (w d) : costalk w d ⟶ stalk w d
  decomposition (w q) (h : Reduced w q) : Decomposition shifted w (bott q)
  dense (w q) (h : Reduced w q) : (stalk w (middle w)).obj (bott q) ≃ₗ[O p] O p
  normalized (w) : (stalk w (middle w)).obj (shifted w 0) ≃ₗ[O p] O p
  vanish (v w t) (h : Bruhat v w) (other : v≠w ∨ t≠0) : Subsingleton ((stalk w (middle w)).obj (shifted v t))
  [free (v w t) : Module.Free (O p) ((stalk w (middle w)).obj (shifted v t))]
  [finite (v w t) : Module.Finite (O p) ((stalk w (middle w)).obj (shifted v t))]
attribute [instance] Geometry.add Geometry.free Geometry.finite

variable (G : Geometry D p C) (w : Perm D) (q : Word D) (h : Reduced w q)

theorem unique_top :
    let S:=G.decomposition w q h
    ∃!i : Fin S.n,S.label i=w ∧ S.shift i=0 := by
  classical
  let S:=G.decomposition w q h
  let F:=G.stalk w (middle w)
  let P:=fun j : Fin S.n=>G.shifted (S.label j) (S.shift j)
  let coord := F.mapIso S.sumIso ≪≫ F.mapBiproduct P ≪≫ ModuleCat.biproductIsoPi (fun j=>F.obj (P j))
  have total : (∑j : Fin S.n, Module.finrank (O p) (F.obj (P j)))=1 := by
    rw [←Module.finrank_pi_fintype]
    exact coord.toLinearEquiv.finrank_eq.symm.trans ((G.dense w q h).finrank_eq.trans (Module.finrank_self (O p)))
  have piece (j : Fin S.n) :
      Module.finrank (O p) (F.obj (P j))=if S.label j=w ∧ S.shift j=0 then 1 else 0 := by
    by_cases hit:S.label j=w ∧ S.shift j=0
    · rw [if_pos hit]
      change Module.finrank (O p) ((G.stalk w (middle w)).obj (G.shifted (S.label j) (S.shift j)))=1
      rw [hit.1,hit.2,(G.normalized w).finrank_eq,Module.finrank_self]
    · rw [if_neg hit]
      letI : Subsingleton (F.obj (P j)) := G.vanish _ _ _ (S.support j) (by tauto)
      exact Module.finrank_zero_of_subsingleton (R:=O p)
  simp_rw [piece] at total
  let T:=Finset.univ.filter (fun j : Fin S.n=>S.label j=w ∧ S.shift j=0)
  have card:T.card=1:=by simpa [T,Finset.sum_boole] using total
  obtain ⟨i,single⟩:=Finset.card_eq_one.mp card
  have test (j): S.label j=w ∧ S.shift j=0 ↔ j=i := by
    change _ ↔ j=i
    have hj : j∈T ↔ j=i:=by simp [single]
    simpa [T] using hj
  exact ⟨i,(test i).mpr rfl,fun j hj=>(test j).mp hj⟩

def retract :
    Σ' (i : G.shifted w 0⟶G.bott q) (p : G.bott q⟶G.shifted w 0),i≫p=𝟙 _ := by
  classical
  let S:=G.decomposition w q h
  let ex := (unique_top G w q h).exists
  let j := Classical.choose ex
  have hj : S.label j=w ∧ S.shift j=0 := Classical.choose_spec ex
  let P:=fun i : Fin S.n=>G.shifted (S.label i) (S.shift i)
  let iso : P j≅G.shifted w 0 := eqToIso (congrArg₂ G.shifted hj.1 hj.2)
  refine ⟨iso.inv≫biproduct.ι P j≫S.sumIso.inv,S.sumIso.hom≫biproduct.π P j≫iso.hom,?_⟩
  simp

/-- The JMW fibre for the natural costalk-to-stalk transformation. -/
def fibres : Fibres D p C where
  parity w:=G.shifted w 0
  bott:=G.bott
  costalk:=G.costalk
  stalk:=G.stalk
  naturalMap:=G.naturalMap
  incl w q h:=(retract G w q h).1
  proj w q h:=(retract G w q h).2.1
  splits w q h:=(retract G w q h).2.2

local instance (t : Prime) : Fact t.val.Prime := ⟨t.property⟩

/-- Apply the unshifted integral retractions at every prime to the same
fixed word and the same pair of Schubert labels. The sole per-divisor
numerical input is the already constructed middle form of 4F.1. -/
theorem every_word {D n : ℕ} (hn : n≠0) (I : Integral D)
    (A : Prime → Type) [∀t,Category.{0} (A t)] [∀t,Preadditive (A t)] [∀t,HasFiniteBiproducts (A t)]
    (T : ∀t : Prime, Geometry D t.val (A t)) (change : ∀t,CoefficientChange I (fibres (T t)))
    (x w : Perm D) (forms : ∀t : Prime,t.val∣n → ParityMatrix (fibres (T t)) x w n)
    (q : Word D) (reduced : Reduced w q) :
    ∃ H : AddSubgroup (Coker (I.naturalMap x q (middle x)).toIntLinearMap),
      Nonempty (Coker (I.naturalMap x q (middle x)).toIntLinearMap ≃+ ZMod n × H) :=
  every_reduced_word hn I A (fun t=>fibres (T t)) change x w forms q reduced

end MuThree.Application.FlagReducedWords
