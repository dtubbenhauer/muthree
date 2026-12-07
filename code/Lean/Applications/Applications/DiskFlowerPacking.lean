import Applications.WebDiskoid

/-! §4I, the quantitative packing result for a simple triangulated web disk.
A side starts at its given origin and ends at the origin of its successor.
Boundary vertices represent the regions between successive boundary legs. -/
namespace MuThree.Application.WebDiskoid
open Finset
open scoped BigOperators

namespace Disk
abbrev V (T : Disk) := Fin T.vertices
abbrev D (T : Disk) := Side T.boundary T.triangles
def rim (T : Disk) : Finset T.V := univ.image (fun i : Fin T.boundary => T.origin (.inl i))
def star (T : Disk) (v : T.V) : Finset T.D := univ.filter (fun s => T.origin s=v)
def nbr (T : Disk) (v : T.V) : Finset T.V := (T.star v).image (fun s => T.origin (next s))
def rev (T : Disk) (s : T.D) := T.sides.symm (opposite (T.sides s))
def rot (T : Disk) (s : T.D) := next (T.rev s)

theorem rim_card (T : Disk) : T.rim.card=T.boundary := by
  simp [rim,Finset.card_image_of_injective _ T.simpleBoundary]

theorem star_card (T : Disk) (v : T.V) : (T.star v).card=T.valence v := rfl

@[simp] theorem rev_rev (T : Disk) (s : T.D) : T.rev (T.rev s)=s := by
  simp [rev,opposite]

@[simp] theorem rev_origin (T : Disk) (s : T.D) : T.origin (T.rev s)=T.origin (next s) := T.meet s
@[simp] theorem rot_origin (T : Disk) (s : T.D) : T.origin (T.rot s)=T.origin s := by
  have := T.rev_origin (T.rev s)
  simpa only [rev_rev,rot] using this.symm

theorem nbr_card (T : Disk) (v : T.V) : (T.nbr v).card=T.valence v := by
  unfold nbr
  rw [←star_card]
  apply Finset.card_image_of_injOn
  intro a ha b hb e
  exact T.noParallel _ _ ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) e

theorem nbr_mem (T : Disk) {v u : T.V} :
    u∈T.nbr v ↔ ∃s, T.origin s=v ∧ T.origin (next s)=u := by simp [nbr,star]

theorem nbr_symm (T : Disk) {v u : T.V} (h : u∈T.nbr v) : v∈T.nbr u := by
  obtain ⟨s,e,f⟩ := T.nbr_mem.mp h
  exact T.nbr_mem.mpr ⟨T.rev s,(T.rev_origin s).trans f,(T.rot_origin s).trans e⟩

theorem nbr_no_self (T : Disk) (v : T.V) : v∉T.nbr v := by
  intro h
  obtain ⟨s,e,f⟩ := T.nbr_mem.mp h
  exact T.noLoops s (e.trans f.symm)

def closed (T : Disk) (v : T.V) := insert v (T.nbr v)
def singular (T : Disk) := univ.filter fun v : T.V => v∉T.rim ∧ T.valence v≠6
def exceptions (T : Disk) := T.rim ∪ T.singular
def good (T : Disk) := (T.exceptions.biUnion T.closed)ᶜ

theorem closed_card (T : Disk) (v : T.V) : (T.closed v).card=T.valence v+1 := by
  simp [closed,T.nbr_no_self,T.nbr_card]

theorem closed_symm (T : Disk) {v u : T.V} (h : u∈T.closed v) : v∈T.closed u := by
  rcases Finset.mem_insert.mp h with rfl|h
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (T.nbr_symm h)

theorem good_regular (T : Disk) {v u : T.V} (h : v∈T.good) (hu : u∈T.closed v) :
    u∉T.rim ∧ T.valence u=6 := by
  have ng : u∉T.exceptions := fun su => (Finset.mem_compl.mp h)
    (Finset.mem_biUnion.mpr ⟨u,su,T.closed_symm hu⟩)
  simp [exceptions,singular] at ng
  exact ⟨ng.1,ng.2 ng.1⟩

theorem valence_sum (T : Disk) : ∑v, T.valence v=2*T.edges := by
  have h := Finset.card_eq_sum_card_fiberwise (s:=univ) (t:=univ) (f:=T.origin)
    (fun x _ => Finset.mem_univ (T.origin x))
  rw [Finset.card_univ,Fintype.card_congr T.sides,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at h
  simpa [valence,Nat.mul_comm] using h.symm

/-- The exact disk Gauss–Bonnet identity, counting every boundary incidence.
It yields the linear exception budget without evenness of the valences. -/
theorem curvature (T : Disk) (flat : T.Nonpositive) :
    (∑v∈T.rim, T.valence v) + (∑v∈T.rimᶜ,(T.valence v-6)) + 6 = 4*T.boundary := by
  have low (v : T.V) (h : v∈T.rimᶜ) : 6≤T.valence v := by
    apply flat
    intro i eq
    exact (Finset.mem_compl.mp h) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq⟩)
  have s : (∑v∈T.rimᶜ,T.valence v)=(∑v∈T.rimᶜ,(T.valence v-6))+6*T.rimᶜ.card := by
    rw [Nat.mul_comm 6,←Nat.nsmul_eq_mul,←Finset.sum_const,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v h=>by have := low v h;omega
  have total :=  Finset.sum_add_sum_compl T.rim T.valence
  rw [T.valence_sum,s] at total
  have card := Finset.card_add_card_compl T.rim
  rw [T.rim_card,Fintype.card_fin] at card
  have e := T.euler
  have sides := side_count T
  omega

theorem singular_budget (T : Disk) (flat : T.Nonpositive) :
    ∑v∈T.singular, (T.valence v+1) ≤ 8*(∑v∈T.rimᶜ,(T.valence v-6)) := by
  calc
      _ ≤ ∑v∈T.singular, 8*(T.valence v-6) := by
        apply Finset.sum_le_sum
        intro v h
        obtain ⟨off,neq⟩ := (Finset.mem_filter.mp h).2
        have low := flat v fun i e=>off (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e⟩)
        omega
      _ = 8*(∑v∈T.singular,(T.valence v-6)) := (Finset.mul_sum ..).symm
      _ ≤ _ := by
        apply Nat.mul_le_mul_left
        apply Finset.sum_le_sum_of_subset
        intro v hv
        exact Finset.mem_compl.mpr ((Finset.mem_filter.mp (show v∈T.singular from hv)).2.1)

theorem exception_budget (T : Disk) (flat : T.Nonpositive) :
    T.goodᶜ.card≤33*T.boundary := by
  have diss : Disjoint T.rim T.singular := Finset.disjoint_left.mpr fun _ hr hs=>(Finset.mem_filter.mp hs).2.1 hr
  have sb := T.singular_budget flat
  have curv := T.curvature flat
  calc
    _ = (T.exceptions.biUnion T.closed).card := by simp [good]
    _ ≤ ∑v∈T.exceptions, (T.closed v).card := Finset.card_biUnion_le
    _ = (∑v∈T.rim,T.valence v)+T.boundary+(∑v∈T.singular,(T.valence v+1)) := by
      simp [exceptions,Finset.sum_union diss,closed_card,Finset.sum_add_distrib,rim_card]
    _ ≤ _ := by omega

/-- The seven vertices are the actual bounded hexagons of the primal web:
the center and its six distinct neighbors. -/
theorem seven_faces (T : Disk) {v : T.V} (h : v∈T.good) :
    (T.closed v).card=7 ∧ ∀u∈T.closed v,u∉T.rim ∧ T.valence u=6 := by
  have self : v∈T.closed v := Finset.mem_insert_self _ _
  exact ⟨by rw [closed_card,(T.good_regular h self).2],fun _ hu=>T.good_regular h hu⟩

/-- The two seven-face patches intersect or have edges between them. Even
a meeting at a primal trivalent vertex makes two of the dual faces adjacent. -/
def Touch (T : Disk) (v u : T.V) : Prop :=
  ∃ a∈T.closed v, ∃ b∈T.closed u, b∈T.closed a

def reach (T : Disk) (v : T.V) :=
  (T.closed v).biUnion fun a => (T.closed a).biUnion fun b =>
    if T.valence b=6 then T.closed b else ∅

theorem touch_symm (T : Disk) {v u : T.V} (h : T.Touch v u) : T.Touch u v := by
  obtain ⟨a,ha,b,hb,e⟩ := h
  exact ⟨b,hb,a,ha,T.closed_symm e⟩

theorem touch_reach (T : Disk) {v u : T.V} (hu : u∈T.good) (h : T.Touch v u) : u∈T.reach v := by
  obtain ⟨a,ha,b,hb,e⟩ := h
  exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_biUnion.mpr ⟨b,e,by
    simpa [(T.good_regular hu hb).2] using (T.closed_symm hb)⟩⟩

theorem reach_card (T : Disk) {v : T.V} (hv : v∈T.good) : (T.reach v).card≤343 := by
  have cr (a : T.V) (h : a∈T.closed v) : (T.closed a).card=7 := by
    rw [closed_card,(T.good_regular hv h).2]
  calc
    _ ≤ ∑ a ∈ T.closed v, ((T.closed a).biUnion fun b => if T.valence b=6 then T.closed b else ∅).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ T.closed v, 49 := by
      apply Finset.sum_le_sum
      intro a ha
      calc
        _ ≤ ∑ b ∈ T.closed a, (if T.valence b=6 then T.closed b else ∅).card := Finset.card_biUnion_le
        _ ≤ ∑ _b ∈ T.closed a, 7 := by
          apply Finset.sum_le_sum
          intro b _
          split_ifs with hb <;> simp [closed_card, hb]
        _ = _ := by simp [cr a ha]
    _ = _ := by simp [(T.seven_faces hv).1]

def Separated (T : Disk) (P : Finset T.V) := ∀v∈P,∀u∈P,v≠u → ¬T.Touch v u

/-- A maximal separated packing covers the good centers by sets of size
at most 343. The result permits unbounded singular valences. -/
theorem pack_good (T : Disk) : ∃P⊆T.good, T.Separated P ∧ T.good.card≤343*P.card := by
  classical
  let choices := T.good.powerset.filter T.Separated
  have start : ∅∈choices := by simp [choices,Separated]
  obtain ⟨P,⟨hP,maxP⟩⟩ := choices.exists_maximal ⟨∅,start⟩
  obtain ⟨sub,sep⟩ := Finset.mem_filter.mp hP
  have sub' := Finset.mem_powerset.mp sub
  refine ⟨P,sub',sep,?_⟩
  have cover : T.good⊆P.biUnion T.reach := by
    intro u hu
    by_contra miss
    have avoid (v : T.V) (hv : v∈P) : ¬ T.Touch v u := fun t =>
      miss (Finset.mem_biUnion.mpr ⟨v,hv,T.touch_reach hu t⟩)
    have no : u∉P := by
      intro hp
      have self : u∈T.closed u := Finset.mem_insert_self _ _
      exact avoid u hp ⟨u,self,u,self,self⟩
    have bigger : insert u P∈choices := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hu sub'),?_⟩
      intro x hx y hy ne
      rcases Finset.mem_insert.mp hx with eqx|xin
      · subst x
        rcases Finset.mem_insert.mp hy with eqy|yin
        · exact (ne eqy.symm).elim
        · exact fun t=>avoid _ yin (T.touch_symm t)
      · rcases Finset.mem_insert.mp hy with eqy|yin
        · subst y;exact avoid _ xin
        · exact sep _ xin _ yin ne
    exact no (maxP bigger (Finset.subset_insert _ _) (Finset.mem_insert_self _ _))
  calc
    _ ≤ (P.biUnion T.reach).card := Finset.card_le_card cover
    _ ≤ ∑v∈P,(T.reach v).card := Finset.card_biUnion_le
    _ ≤ ∑_v∈P,343 := Finset.sum_le_sum fun v hv=>T.reach_card (sub' hv)
    _ = _ := by simp [Nat.mul_comm]

theorem near_maximal_packing (T : Disk) (flat : T.Nonpositive) :
    ∃P⊆T.good, T.Separated P ∧
    (∀v∈P, (T.closed v).card=7 ∧ ∀u∈T.closed v,u∉T.rim ∧ T.valence u=6) ∧
    T.rimᶜ.card≤33*T.boundary+343*P.card := by
  obtain ⟨P,sub,sep,budget⟩ := T.pack_good
  refine ⟨P,sub,sep,fun _ h=>T.seven_faces (sub h),?_⟩
  have total := Finset.card_add_card_compl T.good
  have rest := T.exception_budget flat
  have allv := Finset.card_le_univ T.rimᶜ
  omega

theorem rot_surjective (T : Disk) : Function.Surjective T.rot := by
  intro d
  obtain ⟨n,hn⟩ := (T.oneLink (T.rot d) d).mp (T.rot_origin d)
  refine ⟨T.rot^[n] d,?_⟩
  rw [←Function.iterate_succ_apply' T.rot n d,Function.iterate_succ_apply T.rot n d]
  exact hn

noncomputable def rotPerm (T : Disk) : Equiv.Perm T.D :=
  Equiv.ofBijective T.rot ((Finite.injective_iff_surjective.mpr T.rot_surjective).bijective_of_finite)

@[simp] theorem rotPerm_apply (T : Disk) (d) : T.rotPerm d=T.rot d := rfl

theorem star_cycle (T : Disk) (v : T.V) : T.rotPerm.IsCycleOn (T.star v : Set T.D) := by
  refine ⟨⟨?_,T.rotPerm.injective.injOn,?_⟩,?_⟩
  · intro a ha
    simpa [star] using ha
  · intro a ha
    obtain ⟨b,e⟩ := T.rot_surjective a
    refine ⟨b,?_,e⟩
    have h := T.rot_origin b
    rw [e] at h
    simp [star] at ha ⊢
    exact h.symm.trans ha
  · intro a ha b hb
    obtain ⟨n,hn⟩ := (T.oneLink a b).mp (((Finset.mem_filter.mp ha).2).trans ((Finset.mem_filter.mp hb).2).symm)
    refine ⟨(n:ℤ),?_⟩
    rw [zpow_natCast,Equiv.Perm.coe_pow]
    exact hn

/-- Moving to the next side in the central link crosses a real triangle
and gives an edge joining the two consecutive petals. -/
theorem triangle_wedge (T : Disk) (s : T.D) (off : T.origin (next s)∉T.rim) :
    T.origin (next (T.rot s))∈T.nbr (T.origin (next s)) := by
  have r := T.rev_origin s
  generalize e : T.rev s=d at r
  cases d with
  | inl i => exact (off (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,r⟩)).elim
  | inr f =>
    obtain ⟨j,c⟩ := f
    have three : next (next (next (Sum.inr (j,c) : T.D)))=Sum.inr (j,c) := by fin_cases c <;> rfl
    have edge := T.nbr_mem.mpr (show ∃d, T.origin d=T.origin (next (T.rot s)) ∧
        T.origin (next d)=T.origin (next s) from ⟨next (T.rot s),rfl,by
          change T.origin (next (next (next (T.rev s))))=_
          rw [e,three,r]⟩)
    exact T.nbr_symm edge

/-- Cyclically ordered actual neighbors. They exhaust all six sides of the
center, and each adjacent pair is the other edge of a triangle at the center. -/
theorem six_petals (T : Disk) {v : T.V} (hv : v∈T.good) :
    ∃ p : Fin 6 → T.V, Function.Injective p ∧
      (∀u, u∈T.nbr v ↔ ∃i,p i=u) ∧
      (∀i, p i∉T.rim ∧ T.valence (p i)=6 ∧ p (i+1)∈T.nbr (p i)) := by
  classical
  obtain ⟨a,ha⟩ := T.usesVertices v
  have origin : a∈T.star v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩
  have degree : (T.star v).card=6 := (T.star_card v).trans
    (T.good_regular hv (Finset.mem_insert_self _ _)).2
  have cyclic := T.star_cycle v
  let d := fun i : Fin 6 => (T.rotPerm^i.val) a
  let p := fun i : Fin 6 => T.origin (next (d i))
  have inside (i : Fin 6) : d i∈T.star v := by
    change (T.rotPerm ^ i.val) a ∈ T.star v
    rw [Equiv.Perm.coe_pow]
    exact cyclic.1.mapsTo.iterate i.val origin
  have source (i : Fin 6) : T.origin (d i)=v := (Finset.mem_filter.mp (inside i)).2
  have adj (i : Fin 6) : p i∈T.nbr v := T.nbr_mem.mpr ⟨d i,source i,rfl⟩
  have step (i : Fin 6) : d (i+1)=T.rot (d i) := by
    change (T.rotPerm^(i+1).val) a=T.rotPerm ((T.rotPerm^i.val) a)
    rw [←Equiv.Perm.mul_apply,←pow_succ']
    apply (cyclic.pow_apply_eq_pow_apply origin).mpr
    rw [degree]
    change ((i.val+1)%6)%6=(i.val+1)%6
    simp
  refine ⟨p,?_,?_,?_⟩
  · intro i j eq
    have e := T.noParallel _ _ ((source i).trans (source j).symm) eq
    have m := (cyclic.pow_apply_eq_pow_apply origin).mp e
    rw [degree] at m
    exact Fin.ext (by simpa [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using m)
  · intro u
    constructor
    · intro hu
      obtain ⟨s,hs,he⟩ := T.nbr_mem.mp hu
      obtain ⟨n,hn,h⟩ := cyclic.exists_pow_eq origin (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩)
      refine ⟨⟨n,by omega⟩,?_⟩
      simpa only [p,d,h] using he
    · rintro ⟨i,rfl⟩; exact adj i
  · intro i
    have reg := T.good_regular hv (Finset.mem_insert_of_mem (adj i))
    refine ⟨reg.1,reg.2,?_⟩
    simpa only [p,step] using T.triangle_wedge (d i) reg.1

theorem packed_flowers (T : Disk) (flat : T.Nonpositive) :
    ∃P⊆T.good, T.Separated P ∧
    (∀v∈P,∃p : Fin 6→T.V, Function.Injective p ∧ (∀u,u∈T.nbr v ↔ ∃i,p i=u) ∧
      ∀i,p i∉T.rim ∧ T.valence (p i)=6 ∧ p (i+1)∈T.nbr (p i)) ∧
    T.rimᶜ.card≤33*T.boundary+343*P.card := by
  obtain ⟨P,sub,sep,_,budget⟩ := T.near_maximal_packing flat
  exact ⟨P,sub,sep,fun _ h=>T.six_petals (sub h),budget⟩

/-- Finite-inequality form of the asymptotic implication. If b²≤A·F
and b≥66A, then b²≤686A·#P. The complementary upper bound is #P≤F. -/
theorem quadratic_packing (T : Disk) (flat : T.Nonpositive) (A : ℕ)
    (many : T.boundary^2≤A*T.rimᶜ.card) (large : 66*A≤T.boundary) :
    ∃P⊆T.good, T.Separated P ∧ T.boundary^2≤686*A*P.card ∧ P.card≤T.rimᶜ.card := by
  obtain ⟨P,sub,sep,_,budget⟩ := T.near_maximal_packing flat
  have small : P⊆T.rimᶜ := by
    intro x hx
    exact Finset.mem_compl.mpr (T.good_regular (sub hx) (Finset.mem_insert_self _ _)).1
  refine ⟨P,sub,sep,?_,Finset.card_le_card small⟩
  have h := Nat.mul_le_mul_left A budget
  have t := Nat.mul_le_mul_right T.boundary large
  nlinarith
end Disk
end MuThree.Application.WebDiskoid
