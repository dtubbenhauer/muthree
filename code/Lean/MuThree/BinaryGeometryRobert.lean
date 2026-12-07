import MuThree.BinaryGeometrySize

/-! The finite expansion resolves the red edge choices on the actual sewn
web. Every orientation, including every nonfitting one, appears exactly
once. Robert's termwise evaluation is needed only for these local summands;
their signed total is deduced here and descends from the rational comparison
to the integral scalar coordinate. -/
namespace MuThree.BinaryGeometry.Robert
open BinaryRail MuThree.BinaryGeometry.Cells MuThree.BinaryGeometry.Numbering MuThree.BinaryGeometry.FoamSites
open MuThree.BinaryGeometry.PhysicalMinimal MuThree.BinaryGeometry.Perimeters MuThree.BinaryGeometry.Census
open MuThree.BinaryGeometry.Fitting MuThree.MixedHom

noncomputable def edgeRoster (w : List Move) : Roster (Edge (ofWord w)) := by
  let p := ofWord w
  let js := joins w
  let j (z : {u // u∈js}) : NamedJoin p := ⟨z.val,(joins_exact w _).mp z.property⟩
  apply cover (((vertices w).items.map Sum.inl) ++ js.attach.map (fun z => Sum.inr (j z)))
  intro k
  cases k with
  | inl x => exact List.mem_append_left _ (List.mem_map.mpr ⟨x,(vertices w).full _,rfl⟩)
  | inr k =>
    let z : {u // u∈js} := ⟨k.val,(joins_exact w _).mpr k.property⟩
    exact List.mem_append_right _ (List.mem_map.mpr ⟨z,List.mem_attach _ _,rfl⟩)

private noncomputable def extensions {A : Type} [DecidableEq A] : List A → List (A→Bool)
  | [] => [fun _ => false]
  | a::as => (extensions as).flatMap fun f => [false,true].map (fun b x => if x=a then b else f x)

private theorem extensions_full {A : Type} [DecidableEq A] (xs : List A) (target : A→Bool) :
    ∃ f∈extensions xs, ∀ x∈xs, f x=target x := by
  induction xs with
  | nil => exact ⟨_,List.mem_cons_self,by simp⟩
  | cons a as ih =>
    obtain ⟨g,hg,matchTail⟩ := ih
    refine ⟨fun x => if x=a then target a else g x,List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨target a,by cases target a <;> simp,rfl⟩⟩,?_⟩
    intro x hx
    by_cases h : x=a <;> simp_all

noncomputable def allOrientations (w : List Move) : Roster (IncidenceOrientation (ofWord w)) := by
  classical
  let r := edgeRoster w
  let fs := extensions r.items
  have full (f : Edge (ofWord w)→Bool) : f∈fs := by
    obtain ⟨g,hg,same⟩ := extensions_full r.items f
    exact (funext (fun x => same x (r.full x))) ▸ hg
  exact (cover fs full).map (realize _) (fun φ => ⟨_,realize_read _ φ⟩)

theorem length_subset [DecidableEq A] (xs ys : List A) (nd : xs.Nodup) (incl : ∀ x∈xs,x∈ys) : xs.length≤ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have has := incl x (by simp)
    have step := ih (ys.erase x) tail (fun a ha => (List.mem_erase_of_ne (by intro e; exact fresh (e ▸ ha))).mpr (incl a (by simp [ha])))
    rw [List.length_erase_of_mem has] at step
    have := List.length_pos_of_mem has
    simp;omega

noncomputable def fits (w : List Move) (φ : IncidenceOrientation (ofWord w)) : Bool := by classical exact decide (ActualLevels _ φ)

theorem count_all (n : Nat) (hn : 4≤n) : ((allOrientations (wordFor n)).items.filter (fits _)).length=n := by
  classical
  let w := wordFor n
  let all := allOrientations w
  obtain ⟨⟨os,nd,len,exactly⟩,_⟩ := binary_web_census_and_matching n hn
  have mem (φ : IncidenceOrientation (ofWord w)) : φ∈all.items.filter (fits w) ↔ φ∈os := by
    rw [exactly]; simp [fits,all.full,w]
  have eq := Nat.le_antisymm (length_subset _ _ (List.filter_sublist.nodup all.distinct) (fun φ => (mem φ).mp))
    (length_subset _ _ nd (fun φ => (mem φ).mpr))
  exact eq.trans len

/-- The term law has arbitrary coefficient type and arbitrary finite index,
independent of the chosen binary word or the ultimate number of fits. -/
structure TermLaw (A : Type) (os : List A) (fit : A→Bool) (scalar : Int) where
  negative : Bool
  contribution : A→Int
  contributes (a : A) : contribution a = if fit a then (if negative then -1 else 1) else 0
  resolution : rationalize scalar = rationalize ((os.map contribution).sum)

theorem measured (n : Nat) (hn : 4≤n) (z : Int)
    (robert : TermLaw _ (allOrientations (wordFor n)).items (fits _) z) : z.natAbs=n := by
  let w := wordFor n
  have eq := rationalize_faithful robert.resolution
  change z= _ at eq
  have subst : robert.contribution=fun a => if fits w a then (if robert.negative then -1 else 1) else 0 := funext robert.contributes
  rw [subst,red_terms,count_all n hn] at eq
  rw [eq]
  cases robert.negative <;> simp

end MuThree.BinaryGeometry.Robert
