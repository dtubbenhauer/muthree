import MuThree.RedGrading

/-! Manuscript Lemma 3B.3. In a strong fitting orientation take a
directed edge and return along a directed walk. Extract a simple cycle
of edge indices, reverse precisely its edges, and compare the actual
outdegrees. Parallel edges retain their distinct indices. -/
namespace MuThree.RedGrading
variable {E V : Type} [DecidableEq E] [DecidableEq V]

inductive Walk (s t : E → V) : V → List E → V → Prop where
  | nil (v) : Walk s t v [] v
  | step (e : E) {es v} : Walk s t (t e) es v → Walk s t (s e) (e::es) v

omit [DecidableEq E] [DecidableEq V] in
private theorem split_walk {s t : E → V} {a b} {xs ys : List E}
    (w : Walk s t a (xs++ys) b) : ∃c, Walk s t a xs c ∧ Walk s t c ys b := by
  induction xs generalizing a with
  | nil => exact ⟨a,.nil _,w⟩
  | cons x xs ih =>
    cases w with | step _ tail =>
      obtain ⟨c,h,g⟩ := ih tail
      exact ⟨c,.step _ h,g⟩

private theorem repeated {xs : List E} (hn : ¬xs.Nodup) :
    ∃x, ∃p m q : List E, xs=p++(x::m)++(x::q) := by
  induction xs with
  | nil => simp at hn
  | cons x xs ih =>
    by_cases h : x∈xs
    · obtain ⟨m,q,rfl⟩ := List.append_of_mem h
      exact ⟨x,[],m,q,rfl⟩
    · obtain ⟨y,p,m,q,eqn⟩ := ih (fun nd => hn (List.nodup_cons.mpr ⟨h,nd⟩))
      exact ⟨y,x::p,m,q,by simp [eqn]⟩

omit [DecidableEq V] in
theorem simple_cycle {s t : E → V} (xs : List E) (v : V) (w : Walk s t v xs v) (used : xs≠[]) :
    ∃ c es, Walk s t c es c ∧ es.Nodup ∧ es≠[] := by
  by_cases nd : xs.Nodup
  · exact ⟨v,xs,w,nd,used⟩
  · obtain ⟨e,p,m,q,eqn⟩ := repeated nd
    have w' : Walk s t v (p++((e::m)++(e::q))) v := by simpa [eqn,List.append_assoc] using w
    obtain ⟨a,_,wa⟩ := split_walk w'
    obtain ⟨b,middle,back⟩ := split_walk wa
    have a0 : a=s e := by cases middle; rfl
    have b0 : b=s e := by cases back; rfl
    have closed : Walk s t (s e) (e::m) (s e) := by simpa only [a0,b0] using middle
    exact simple_cycle (e::m) (s e) closed (by simp)
termination_by xs.length
decreasing_by simp [eqn]; omega

omit [DecidableEq E] in
private theorem balance {s t : E → V} (a b : V) (xs : List E) (w : Walk s t a xs b) (v : V) :
    (xs.map s).count v+(if b=v then 1 else 0)=(xs.map t).count v+(if a=v then 1 else 0) := by
  induction w with
  | nil => simp
  | step e _ ih =>
    simp only [List.map_cons,List.count_cons,beq_iff_eq]
    by_cases h : s e=v <;> by_cases k : t e=v <;> simp_all <;> omega

private theorem perm_parts (allEdges es : List E) (nd : allEdges.Nodup) (sd : es.Nodup)
    (h : ∀ e∈es,e∈allEdges) :
    allEdges.Perm (es++allEdges.filter (fun x => decide (x∉es))) := by
  apply List.perm_iff_count.mpr
  intro x
  rw [List.count_append,nd.count,sd.count,List.Nodup.count (nd.filter _)]
  by_cases m : x∈es
  · simp [m,h x m]
  · simp [m]

def src (G : Graph) (o : Fin G.e → Bool) (i : Fin G.e) := if o i then (G.ends i).1 else (G.ends i).2
def dest (G : Graph) (o : Fin G.e → Bool) (i : Fin G.e) := if o i then (G.ends i).2 else (G.ends i).1

theorem reverse_cycle (G : Graph) (o : Fin G.e → Bool) (v : Fin G.v) (xs : List (Fin G.e))
    (w : Walk (src G o) (dest G o) v xs v) (used : xs≠[]) :
    ∃o' : Fin G.e → Bool, o'≠o ∧ ∀i, out G o' i=out G o i := by
  obtain ⟨v,es,closed,nd,nonempty⟩ := simple_cycle _ _ w used
  let flip (e : Fin G.e) := if e∈es then !(o e) else o e
  have hit (e) (h : e∈es) : src G flip e=dest G o e := by cases b : o e <;> simp [flip,src,dest,h,b]
  have miss (e) (h : e∉es) : src G flip e=src G o e := by simp [flip,src,h]
  refine ⟨flip,?_,?_⟩
  · cases es with
    | nil => contradiction
    | cons e l =>
      intro eqn
      have h := congrFun eqn e
      cases b : o e <;> simp [flip,b] at h
  · intro i
    let allEdges := List.finRange G.e
    let rest := allEdges.filter (fun e => decide (e∉es))
    have unique : allEdges.Nodup := by
      apply List.pairwise_iff_getElem.mpr
      intro x y hx hy lt
      simp [allEdges,List.getElem_finRange,Fin.ext_iff]; omega
    have h := perm_parts allEdges es unique nd (fun e _ => by
      have z := List.getElem_mem (l:=allEdges) (n:=e.val) (by simp [allEdges])
      simpa [allEdges,List.getElem_finRange] using z)
    have reindex (q : Fin G.e → Bool) : out G q i=((allEdges.map (src G q)).count i) := by
      change ((List.finRange G.e).map _).count i.val=_
      have words : sources G q=(allEdges.map (src G q)).map Fin.val := by
        simp only [sources,allEdges,List.map_map]
        apply List.map_congr_left
        intro e _; cases he : q e <;> simp [src,he]
      change (sources G q).count i.val=_
      rw [words]
      generalize allEdges.map (src G q)=l
      induction l with
      | nil => rfl
      | cons x l ih => simp [List.count_cons,ih,Fin.ext_iff]
    rw [reindex,reindex,(h.map _).count_eq,(h.map _).count_eq]
    simp only [List.map_append,List.count_append]
    have cyc : es.map (src G flip)=es.map (dest G o) := List.map_congr_left hit
    have others : rest.map (src G flip)=rest.map (src G o) :=
      List.map_congr_left (fun x hx => miss _ (of_decide_eq_true (List.mem_filter.mp hx).2))
    have bal := balance v v es closed i
    change _+ (rest.map (src G flip)).count i=_+ (rest.map (src G o)).count i
    rw [cyc,others]
    omega

/-- For a nonempty non-elliptic exact graph the positive quota gives an
edge. Robert 4.14 supplies a strongly connected fitting orientation for
a minimal admissible graph. Either direction of a loop is distinguished
on its named edge as well. -/
theorem at_least_two (G : Graph) (o : Fin G.e → Bool) (good : fitting G o=true)
    (edge : Fin G.e) (strong : ∀a b, ∃xs, Walk (src G o) (dest G o) a xs b) :
    2≤((Affine.bitWords G.e).filter (fitting G)).length := by
  obtain ⟨xs,back⟩ := strong (dest G o edge) (src G o edge)
  obtain ⟨p,ne,counts⟩ := reverse_cycle G o _ (edge::xs) (.step edge back) (by simp)
  have agrees : level G p=level G o := funext (fun i => by simp only [level,counts])
  have good' : fitting G p=true := by simpa only [fitting,agrees] using good
  let os := (Affine.bitWords G.e).filter (fitting G)
  have ho : o∈os := List.mem_filter.mpr ⟨OrdinaryPlanar.words_complete o,good⟩
  have hp : p∈os := List.mem_filter.mpr ⟨OrdinaryPlanar.words_complete p,good'⟩
  cases h : os with
  | nil => simp [h] at ho
  | cons a l =>
    cases l with
    | nil => simp [h] at ho hp; exact False.elim (ne (hp.trans ho.symm))
    | cons b bs => change 2≤os.length; simp [h]

theorem positive_edge (G : Graph) (o : Fin G.e → Bool) (v : Fin G.v)
    (nonElliptic : 3≤G.half v) (h : fitting G o=true) : Nonempty (Fin G.e) := by
  have mem : v∈List.finRange G.v := by
    have g := List.getElem_mem (l:=List.finRange G.v) (n:=v.val) (by simp)
    simpa [List.getElem_finRange] using g
  have ok : 0≤level G o v := of_decide_eq_true (List.all_eq_true.mp h _ mem)
  have ge : 0<out G o v := by unfold level at ok; omega
  by_cases z : G.e=0
  · have empty : List.finRange G.e=[] := List.eq_nil_of_length_eq_zero (by simp [z])
    simp [out,sources,empty] at ge
  · exact ⟨⟨0,by omega⟩⟩

theorem minimal_scalar_bound (G : Graph) (v : Fin G.v) (nonElliptic : 3≤G.half v)
    (o : Fin G.e → Bool) (h : fitting G o=true)
    (strong : ∀a b, ∃xs, Walk (src G o) (dest G o) a xs b)
    (z : Int) (negative : Bool)
    (resolution : z=(if negative then -1 else 1)*(((Affine.bitWords G.e).filter (fitting G)).length:Int)) :
    2≤z.natAbs := by
  obtain ⟨e⟩ := positive_edge G o v nonElliptic h
  have bound := at_least_two G o h e strong
  rw [resolution]; cases negative <;> simpa using bound

end MuThree.RedGrading
