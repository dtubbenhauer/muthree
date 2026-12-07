import MuThree.BinaryGeometryPairing

/-! Minimality of the *sewn* red graph. Its perimeter arc from x to the
next rim representative is an actual across-contact. Its remaining edges
are precisely the numbered chords. A clockwise perimeter and one chord
leaving each required octagon provide a strongly connected orientation.
An induced proper subset then has strictly fewer edges than the sum of
its required outdegrees. -/
namespace MuThree.BinaryGeometry.PhysicalMinimal
open BinaryRail MuThree.BinaryGeometry.Cells MuThree.BinaryGeometry.Numbering MuThree.BinaryGeometry.Incidence
open MuThree.BinaryGeometry.Fitting MuThree.BinaryGeometry.MarkedCensus MuThree.BinaryGeometry.FoamSites
open MuThree.BinaryGeometry.Web MuThree.BinaryGeometry.Disk MuThree.BinaryGeometry.Rim MuThree.BinaryGeometry.Selected
open MuThree.BinaryGeometry.Minimal MuThree.BinaryGeometry.Perimeters

noncomputable def nameOf (p : Layout) (x : Exposed (binary p)) : NamedFree p := Classical.choose (free_complete p x)

theorem named_inverse (p : Layout) (x : Exposed (binary p)) : exposedKey p (nameOf p x)=x :=
  Subtype.ext (Subtype.ext (Classical.choose_spec (free_complete p x)))

theorem named_injective (p : Layout) {a b : NamedFree p} (eq : exposedKey p a=exposedKey p b) : a=b := by
  have h := congrArg (fun s : Exposed (binary p) => (address p s.val).1) eq
  change (address p (freeSide p a)).1=(address p (freeSide p b)).1 at h
  simpa only [address_free,Sum.inl.injEq] using h

theorem name_exposed (p : Layout) (v : NamedFree p) : nameOf p (exposedKey p v)=v := named_injective p (named_inverse _ _)

def high : Join → FreeKey
  | .rung 0 => .cap false 4 | .rung (j+1) => .bottom j true | .ear j a => .ear j a 0

def low (p : Layout) : Join → FreeKey
  | .rung j => if j=p.gaps then .cap true 0 else .top j 0
  | .ear j a => .top j (a+1)

def chordArc (p : Layout) (j : Join) := (high j, low p j)

private theorem high_inj (a b : Join) (e : high a=high b) : a=b := by
  cases a with
  | ear j a => cases b with | ear => simp_all [high] | rung i => cases i <;> contradiction
  | rung i => cases i <;> cases b with | ear => contradiction | rung j => cases j <;> simp_all [high]

theorem high_iff (w : List Move) (k : NamedFree (ofWord w)) :
    k.val∈(joins w).map high ↔ quota k.val=2 := by
  rw [List.mem_map]
  constructor
  · rintro ⟨j,_,e⟩
    rw [←e]
    cases j with | ear => rfl | rung i => cases i <;> rfl
  · obtain ⟨k,v⟩ := k
    cases k with
    | cap b i =>
      change i<5 at v
      have all : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
      rcases all with rfl|rfl|rfl|rfl|rfl <;> cases b <;> simp [quota]
      exact ⟨.rung 0,(joins_exact _ _).mpr (Nat.zero_le _),rfl⟩
    | ear j a i =>
      cases i with
      | zero => exact fun _ => ⟨.ear j a,(joins_exact _ _).mpr ⟨v.1,v.2.1⟩,rfl⟩
      | succ => simp [quota]
    | top j t | topEnd j => simp [quota]
    | bottom j b =>
      cases b with
      | false => simp [quota]
      | true => exact fun _ => ⟨.rung (j+1),(joins_exact _ _).mpr v,rfl⟩

/-- Names at the two actual selected faces incident to each chord. -/
theorem chord_contacts (p : Layout) (j : NamedJoin p) (k : NamedFree p) :
    (∃ b, (.chord j.val,b)∈railStar p k.val) ↔ k.val=high j.val ∨ k.val=low p j.val := by
  obtain ⟨j,hj⟩ := j; obtain ⟨k,hk⟩ := k
  have pos := p.nonempty
  cases j with
  | ear g a =>
    cases k with
    | cap b i => cases b <;> cases i <;> simp [railStar,high,low] <;> split <;> simp
    | ear j t i => cases i <;> simp [railStar,high,low,eq_comm]
    | top j i => cases i <;> simp [railStar,high,low,eq_comm] <;> split <;> simp
    | topEnd j => simp [railStar,high,low]
    | bottom j b => cases b <;> simp [railStar,high,low] <;> split <;> simp
  | rung g =>
    change g≤p.gaps at hj
    cases g with
    | zero => cases k with
      | cap b i => cases b <;> cases i <;> simp [railStar,high,low,show 0≠p.gaps by omega] <;> split <;> simp_all
      | ear j a i | top j i => cases i <;> simp [railStar,high,low,show 0≠p.gaps by omega] <;> split <;> simp_all <;> omega
      | topEnd j => simp [railStar,high,low,show 0≠p.gaps by omega]
      | bottom j b => cases b <;> simp [railStar,high,low,show 0≠p.gaps by omega] <;> split <;> simp
    | succ g =>
      by_cases last : g+1=p.gaps <;> cases k with
      | cap b i => cases b <;> cases i <;> simp [railStar,high,low,last] <;> split <;> simp_all <;> omega
      | ear j a i | top j i => cases i <;> simp [railStar,high,low,last] <;> split <;> simp_all [validFree] <;> omega
      | topEnd j => simp [railStar,high,low,last]
      | bottom j b => cases b <;> simp [railStar,high,low,last] <;> split <;> simp_all <;> omega

/-- The perimeter edge going from x to rimNext x is the material
across-edge over that exposed side, counted from its two incident faces. -/
theorem rim_contact (p : Layout) (x : Exposed (binary p)) :
    let c := binary p
    let y := c.rimNext x
    label p (.rim y,.across)=.selected y ∧ label p ((sewn _).partner (.rim y,.across))=.selected x := by
  let c := binary p
  let y := c.rimNext x
  obtain ⟨left,right⟩ := across_endpoints p (.rim y)
  change label p (.rim y,.across)=.selected y ∧ label p ((sewn _).partner (.rim y,.across))=.selected x
  rw [left,right]
  constructor
  · exact congrArg FaceId.selected (cornerKey_at c y)
  · change FaceId.selected (cornerKey c ((sewn c).tail ((sewn c).next (.rim x))))=_
    rw [(sewn c).endpoint]
    exact congrArg FaceId.selected (cornerKey_at c x)

noncomputable def vertices (w : List Move) : Roster (NamedFree (ofWord w)) :=
  (cornerRoster w).map (nameOf _) (fun k => ⟨exposedKey _ k,name_exposed _ k⟩)

noncomputable def perimeterArc (p : Layout) (k : NamedFree p) : FreeKey × FreeKey :=
  (k.val,(nameOf p ((binary p).rimNext (exposedKey p k))).val)

noncomputable def arrows (w : List Move) : List (FreeKey × FreeKey) :=
  (vertices w).items.map (perimeterArc (ofWord w)) ++ (joins w).map (chordArc (ofWord w))

private theorem count_sources [DecidableEq V] (xs : List A) (arc : A→V×V) (v : V) :
    Minimal.outdegree (xs.map arc) v=(xs.map (fun a => (arc a).1)).count v := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,Minimal.outdegree,List.countP_cons,List.count_cons] at ih ⊢
    by_cases e : (arc a).1=v <;> simp [e,ih] <;> grind

theorem true_degrees (w : List Move) (k : NamedFree (ofWord w)) : Minimal.outdegree (arrows w) k.val=quota k.val := by
  let p := ofWord w
  have corners : ((vertices w).items.map Subtype.val).Nodup := List.pairwise_map.mpr ((vertices w).distinct.imp (fun h e => h (Subtype.ext e)))
  have one : ((vertices w).items.map Subtype.val).count k.val=1 := by
    rw [corners.count,if_pos (List.mem_map.mpr ⟨k,(vertices w).full k,rfl⟩)]
  have only : ((joins w).map high).Nodup := List.pairwise_map.mpr ((joins_nodup w).imp (fun h e => h (high_inj _ _ e)))
  change (List.countP _ (_ ++ _))=_
  rw [List.countP_append]
  change Minimal.outdegree ((vertices w).items.map (perimeterArc p)) k.val + Minimal.outdegree ((joins w).map (chordArc p)) k.val=_
  rw [count_sources,count_sources]
  change ((vertices w).items.map Subtype.val).count k.val + ((joins w).map high).count k.val=_
  rw [one,only.count]
  simp only [high_iff]
  have q : quota k.val=1 ∨ quota k.val=2 := by unfold quota; split <;> simp
  rcases q with eq|eq <;> simp [eq]

private theorem short_subset [DecidableEq A] (xs ys : List A) (nd : xs.Nodup) (inc : ∀ x∈xs,x∈ys) : xs.length≤ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have has := inc x (by simp)
    have smaller := ih (ys.erase x) tail (fun a ha => (List.mem_erase_of_ne (by intro e; exact fresh (e ▸ ha))).mpr (inc a (by simp [ha])))
    rw [List.length_erase_of_mem has] at smaller
    have positive := List.length_pos_of_mem has
    simp;omega

private theorem closure_iff (R : Roster A) (step : A → A) (inj : ∀ a b, step a=step b → a=b)
    (test : A→Bool) (closed : ∀ a, test a → test (step a)) : ∀ a, test (step a) = test a := by
  classical
  let xs := R.items.filter test
  have mem (a : A) : a∈xs ↔ test a=true := by simp [xs,R.full]
  have nd : xs.Nodup := List.filter_sublist.nodup R.distinct
  have image : (xs.map step).Nodup := List.pairwise_map.mpr (nd.imp (fun d e => d (inj _ _ e)))
  intro a
  cases h : test a with
  | true => exact closed a h
  | false =>
    cases yes : test (step a) with
    | false => rfl
    | true =>
      have fresh : step a∉xs.map step := by
        intro hit; obtain ⟨z,hz,e⟩ := List.mem_map.mp hit
        have eq := inj z a e; subst z
        have bad := (mem a).mp hz
        simp [h] at bad
      have bound := short_subset (step a::xs.map step) xs (List.nodup_cons.mpr ⟨fresh,image⟩) (by
        intro z hz; rcases List.mem_cons.mp hz with rfl|rest
        · exact (mem _).mpr yes
        · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp rest
          exact (mem _).mpr (closed _ ((mem _).mp hb)))
      simp at bound
      omega

theorem perimeter_exits (w : List Move) (S : List FreeKey)
    (hit : ∃ k : NamedFree (ofWord w), k.val∈S) (miss : ∃ k : NamedFree (ofWord w), k.val∉S) :
    ∃ e∈arrows w,e.1∈S ∧ e.2∉S := by
  classical
  let p := ofWord w
  let test (x : Exposed (binary p)) := decide ((nameOf p x).val∈S)
  apply Classical.byContradiction
  intro none
  have closed (x : Exposed (binary p)) (ok : test x) : test ((binary p).rimNext x) := by
    let k := nameOf p x
    have arcMem : perimeterArc p k∈arrows w := List.mem_append_left _ (List.mem_map.mpr ⟨k,(vertices w).full k,rfl⟩)
    have a : (perimeterArc p k).1∈S := of_decide_eq_true ok
    have b : (perimeterArc p k).2∈S := Classical.byContradiction (fun bad => none ⟨_,arcMem,a,bad⟩)
    change (nameOf p ((binary p).rimNext (exposedKey p (nameOf p x)))).val∈S at b
    simpa [test,named_inverse] using b
  have inv (x y : Exposed (binary p)) (eq : (binary p).rimNext x=(binary p).rimNext y) : x=y := by
    simpa [rimPrev_next] using congrArg (binary p).rimPrev eq
  obtain ⟨x,hx⟩ := hit;obtain ⟨y,hy⟩ := miss
  have eq := rim_values_constant p test (closure_iff (cornerRoster w) _ inv test closed) (exposedKey p x) (exposedKey p y)
  simp [test,name_exposed,hx,hy] at eq

/-- A proper nonempty set of actual selected faces induces too few red
edges to reach all its local quotas, for *any* reorientation of that set. -/
theorem sewn_red_minimal (w : List Move) (S : List FreeKey) (distinct : S.Nodup)
    (valid : ∀ k∈S, validFree (ofWord w) k)
    (hit : ∃ k : NamedFree (ofWord w), k.val∈S) (miss : ∃ k : NamedFree (ofWord w), k.val∉S)
    (alt : List (FreeKey × FreeKey)) (induced : alt.length=(arrows w).countP (Minimal.internalEdge S)) :
    ¬∀ k∈S, quota k≤Minimal.outdegree alt k := by
  have deficit := Minimal.shortage S distinct (arrows w) alt (perimeter_exits w S hit miss) induced
  intro ok
  apply deficit
  intro k hk
  have same : Minimal.outdegree (arrows w) k=quota k := true_degrees w ⟨k,valid k hk⟩
  rw [same]
  exact ok k hk

/-- Strong connectivity uses only the oriented material perimeter edges. -/
theorem sewn_red_strong (w : List Move) (u v : NamedFree (ofWord w)) :
    Minimal.DirectedWalk (arrows w) u.val v.val := by
  classical
  let p := ofWord w
  let test (x : Exposed (binary p)) := decide (Minimal.DirectedWalk (arrows w) u.val (nameOf p x).val)
  have advance (x : Exposed (binary p)) (h : test x) : test ((binary p).rimNext x) := by
    let a := nameOf p x
    have edge : perimeterArc p a∈arrows w := List.mem_append_left _ (List.mem_map.mpr ⟨a,(vertices w).full a,rfl⟩)
    have walk : Minimal.DirectedWalk (arrows w) u.val (nameOf p x).val := of_decide_eq_true h
    have result := Minimal.DirectedWalk.step walk edge
    change decide (Minimal.DirectedWalk (arrows w) u.val (nameOf p ((binary p).rimNext x)).val)=true
    apply decide_eq_true
    simpa [perimeterArc,a,named_inverse] using result
  have inj (x y : Exposed (binary p)) (eq : (binary p).rimNext x=(binary p).rimNext y) : x=y := by
    simpa [rimPrev_next] using congrArg (binary p).rimPrev eq
  have constant := rim_values_constant p test (closure_iff (cornerRoster w) _ inj test advance) (exposedKey p u) (exposedKey p v)
  have first : test (exposedKey p u)=true := by simp [test,name_exposed,Minimal.DirectedWalk.start]
  have last := constant.symm.trans first
  simpa [test,name_exposed] using last

end MuThree.BinaryGeometry.PhysicalMinimal
