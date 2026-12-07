import MuThree.OrdinaryOrientation
import MuThree.RedCount
import MuThree.AffineBandPerms

namespace MuThree.OrdinaryPlanar

abbrev Arrows (G : Component W) := Signs G.q × Signs G.n

noncomputable def orientations (G : Component W) : List (Arrows G) := by
  classical
  exact (MuThree.Affine.bitWords G.q).flatMap fun ch=>
    ((MuThree.Affine.bitWords G.n).filter (fun tr=>Fitting G ch tr)).map (Prod.mk ch)

theorem directions_complete (G : Component W) (o : Arrows G) :
    o∈orientations G ↔ Fitting G o.1 o.2 := by
  classical
  obtain ⟨ch,tr⟩ := o
  constructor
  · intro h
    obtain ⟨x,_,p⟩ := List.mem_flatMap.mp h
    obtain ⟨y,mem,e⟩ := List.mem_map.mp p
    have ⟨a,b⟩ := Prod.mk.inj e
    subst ch;subst tr;simpa using (List.mem_filter.mp mem).2
  · intro h
    exact List.mem_flatMap.mpr ⟨ch,words_complete _,List.mem_map.mpr ⟨tr,List.mem_filter.mpr ⟨words_complete _,by simpa using h⟩,rfl⟩⟩

theorem directions_unique (G : Component W) : (orientations G).Nodup := by
  classical
  have per (chs : List (Signs G.q)) (nd : chs.Nodup) :
      (chs.flatMap fun ch=>((MuThree.Affine.bitWords G.n).filter (fun tr=>Fitting G ch tr)).map (Prod.mk ch)).Nodup := by
    induction chs with
    | nil => simp
    | cons ch chs ih =>
      have ⟨skip,dis⟩ := List.nodup_cons.mp nd
      apply List.nodup_append.mpr
      refine ⟨List.pairwise_map.mpr ((List.filter_sublist.nodup (MuThree.Affine.bitWords_nodup _)).imp (fun ne eq=>ne (Prod.mk.inj eq).2)),
        ih dis,?_⟩
      intro x hx y hy e
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨g,hg,range⟩ := List.mem_flatMap.mp hy
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp range
      exact skip ((Prod.mk.inj e).1 ▸ hg)
  exact per _ (MuThree.Affine.bitWords_nodup _)

theorem directions_length (G : Component W) : (orientations G).length=count G := by
  classical
  simp [orientations,count,List.length_flatMap]

/-- An actual assignment to all component edge sets, keeping the lengths and
endpoints of each component. -/
inductive Assignment (W : Web) : List (Component W)→Type where
  | empty : Assignment W []
  | next {g : Component W} {gs : List (Component W)} (o : Arrows g) (rest : Assignment W gs) : Assignment W (g::gs)

noncomputable def simultaneous (W : Web) : (gs : List (Component W))→List (Assignment W gs)
  | [] => [.empty]
  | g::gs => (orientations g).flatMap fun o=>(simultaneous W gs).map (Assignment.next o)

def IsFitting {gs : List (Component W)} : Assignment W gs→Prop
  | .empty => True
  | @Assignment.next _ g _ o rest => Fitting g o.1 o.2 ∧ IsFitting rest

theorem simultaneous_complete (W : Web) {gs : List (Component W)} (a : Assignment W gs) :
    a∈simultaneous W gs ↔ IsFitting a := by
  induction a with
  | empty => simp [simultaneous,IsFitting]
  | next o rest ih =>
    constructor
    · intro h
      obtain ⟨x,valid,tail⟩ := List.mem_flatMap.mp h
      obtain ⟨r,mem,e⟩ := List.mem_map.mp tail
      obtain ⟨rfl,rfl⟩ := Assignment.next.inj e
      exact ⟨(directions_complete _ _).mp valid,ih.mp mem⟩
    · rintro ⟨fit,tail⟩
      exact List.mem_flatMap.mpr ⟨o,(directions_complete _ _).mpr fit,List.mem_map.mpr ⟨rest,ih.mpr tail,rfl⟩⟩

theorem simultaneous_nodup (W : Web) (gs : List (Component W)) : (simultaneous W gs).Nodup := by
  induction gs with
  | nil => simp [simultaneous]
  | cons g gs ih => exact MuThree.Affine.Band.flat_unique _ _ _ (directions_unique g) ih (fun eq=>Assignment.next.inj eq)

def integerProduct : List Nat→Nat
  | [] => 1
  | n::ns => n*integerProduct ns

theorem product_count (W : Web) (gs : List (Component W)) : (simultaneous W gs).length=integerProduct (gs.map count) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [simultaneous,MuThree.Affine.Band.flat_uniform _ _ (simultaneous W gs).length (by intro x _;simp),directions_length,ih]
    rfl

private theorem node_excess (W : Web) (g : Component W) : kappa g≤excess W.bounded := by
  let vs := List.finRange (g.n+1)
  let fs := List.finRange W.bounded.length
  let w := fun j : Fin W.bounded.length=>half W.bounded[j.val]-3
  have nd : (vs.map g.face).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt eq
    have e := congrArg Fin.val (g.injective eq);simp [vs] at e;omega
  have sub : ∀x∈vs.map g.face,x∈fs := fun x _=>List.mem_iff_getElem.mpr ⟨x.val,by simp [fs],by simp [fs]⟩
  have lower := sum_subset w nd sub
  have fetch : fs.map (fun i=>W.bounded[i.val])=W.bounded := by apply List.ext_getElem <;> simp [fs]
  have e : (fs.map w).sum=excess W.bounded := by
    rw [excess_map]
    have e := congrArg (fun a : List (List Dart)=>(a.map (fun f=>half f-3)).sum) fetch
    simpa [w,List.map_map,Function.comp_def] using e
  rw [e,List.map_map] at lower
  exact lower

theorem component_bound (W : Web) (g : Component W) {o : Arrows g} (ok : Fitting g o.1 o.2) :
    count g≤2^(W.legs-2) := by
  have rank := outside_tree g ok
  have sel := node_excess W g
  have upper := (euler_excess W).2
  exact Nat.le_trans (count_le_bits g) (Nat.pow_le_pow_right (by decide) (by omega))

/-- A prime element of ℕ, expressed using Euclid's defining divisibility
property. This includes two as well as odd primes. -/
def Prime (p : Nat) := 1<p ∧ ∀ x y : Nat,p∣x*y → p∣x ∨ p∣y

/-- Second assertion of Lemma 3F.4. Robert's scalar law identifies the
absolute integer scalar with the number of simultaneous fitting directions.
Admissibility supplies a fitting orientation. Euler's bound, the spanning
tree count and multiplicativity over components are deductions. -/
theorem prime_divisor_bound (W : Web) (gs : List (Component W)) (scalar : Int)
    (robert : scalar.natAbs=(simultaneous W gs).length)
    (admissible : ∀g∈gs, ∃o : Arrows g,Fitting g o.1 o.2)
    (p : Nat) (prime : Prime p) (divides : p∣scalar.natAbs) : p≤2^(W.legs-2) := by
  rw [robert,product_count] at divides
  have choose (xs : List (Component W)) (div : p∣integerProduct (xs.map count)) : ∃g∈xs,p∣count g := by
    induction xs with
    | nil =>
      have small := Nat.le_of_dvd (by decide : 0<1) div
      have := prime.1;omega
    | cons g xs ih =>
      rcases prime.2 _ _ div with yes|later
      · exact ⟨g,by simp,yes⟩
      · obtain ⟨c,mem,hit⟩ := ih later
        exact ⟨c,List.mem_cons_of_mem _ mem,hit⟩
  obtain ⟨g,mem,hit⟩ := choose gs divides
  obtain ⟨o,fit⟩ := admissible g mem
  have inside := (directions_complete g o).mpr fit
  have positive : 0<count g := by rw [←directions_length];exact List.length_pos_of_mem inside
  exact Nat.le_trans (Nat.le_of_dvd positive hit) (component_bound W g fit)

/-- Primitive rational resolution into the signed contribution from each
fitting orientation gives the asserted integral endomorphism and a
simultaneous prime-divisor bound for its scalar. -/
theorem resolved_prime_bound (W : Web) (gs : List (Component W)) (P : MixedHom.Presentation)
    (composite cylinder : MixedHom.State P) (negative : Bool)
    (resolution : ∀t, MixedHom.rationalize (MixedHom.evaluate P t composite)=
      MixedHom.rationalize (((simultaneous W gs).map (fun _=>
        (if negative then -1 else 1)*MixedHom.evaluate P t cylinder)).sum))
    (admissible : ∀g∈gs,∃o : Arrows g,Fitting g o.1 o.2) :
    ∃z : Int, composite=MixedHom.scale P z cylinder ∧
      ∀p : Nat,Prime p → p∣z.natAbs → p≤2^(W.legs-2) := by
  let dirs := simultaneous W gs
  let z : Int := (if negative then -1 else 1)*(dirs.length:Int)
  have foam := MixedHom.integral_red_count P composite cylinder dirs (fun _=>true) negative
    (by intro t;simpa [dirs] using resolution t)
  have abs : z.natAbs=dirs.length := by cases negative <;> simp [z]
  have unfiltered : dirs.filter (fun _=>true)=dirs := List.filter_eq_self.mpr (by simp)
  refine ⟨z,by simpa [z,unfiltered] using foam,?_⟩
  exact fun p hp hd=>prime_divisor_bound W gs z abs admissible p hp hd

end MuThree.OrdinaryPlanar
