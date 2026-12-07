import MuThree.StripDouble
import MuThree.StripMoments

/-! Relate actual sparse colored diagram data to the Cauchy products of
word coordinates. Hash table iteration order is immaterial: the proof
tracks the change to each of the three queried coefficients at every
insert. -/
namespace MuThree.StripMass.LocalMoments
open MuThree.StripMoments MuThree.StripMass.Norm

abbrev Entry := (Nat × Nat × Int) × Int
def atomJet (e a : Int) : Jet :=
  ⟨if e=0 then a else 0,if e=1 then a else 0,if e=2 then a else 0⟩

theorem atom_prod (e f a b : Int) (he : 0≤e) (hf : 0≤f) :
    prod (atomJet e a) (atomJet f b) = atomJet (e+f) (a*b) := by
  rcases show e=0 ∨ e=1 ∨ e=2 ∨ 3≤e by omega with rfl|rfl|rfl|he3 <;>
    rcases show f=0 ∨ f=1 ∨ f=2 ∨ 3≤f by omega with rfl|rfl|rfl|hf3 <;>
    simp (disch := omega) [prod,atomJet] <;> grind

def term (i j : Nat) (r : Entry) : Jet :=
    if r.1.1=i ∧ r.1.2.1=j then atomJet r.1.2.2 r.2 else zero

def localJet (x : Hist) (i j : Nat) := sum x.toList (term i j)

def read (x : Hist) (i j : Nat) : Jet :=
  ⟨x.getD (i,j,0) 0,x.getD (i,j,1) 0,x.getD (i,j,2) 0⟩

def addEntry (out : Hist) (r : Entry) := out.insert r.1 (out.getD r.1 0+r.2)

private theorem add_at (out : Hist) (r : Entry) (k : Nat × Nat × Int) :
    (addEntry out r).getD k 0=out.getD k 0+(if r.1=k then r.2 else 0) := by
  by_cases h : r.1=k
  · simp [addEntry,h]
  · simp [addEntry,Std.HashMap.getD_eq_getD_getElem?,Std.HashMap.getElem?_insert,h,show (r.1==k)=false from beq_eq_false_iff_ne.mpr h]

theorem insert_jet (out : Hist) (r : Entry) (i j : Nat) :
    read (addEntry out r) i j = plus (read out i j) (term i j r) := by
  obtain ⟨⟨a,b,e⟩,c⟩:=r
  by_cases ma : a=i <;> by_cases mb : b=j <;>
    simp [read,add_at,term,atomJet,zero,plus,ma,mb]

def combine (x y : Entry) : Entry :=
  ((27*x.1.1+y.1.1,27*x.1.2.1+y.1.2.1,x.1.2.2+y.1.2.2),x.2*y.2)

def bounded (r : Entry) := r.1.1<27 ∧ r.1.2.1<27 ∧ 0≤r.1.2.2

theorem combined_term (i k j l : Fin 27) (x y : Entry) (hx : bounded x) (hy : bounded y) :
    term (27*i.val+k.val) (27*j.val+l.val) (combine x y) =
      prod (term i j x) (term k l y) := by
  obtain ⟨⟨a,b,e⟩,c⟩ := x; obtain ⟨⟨a',b',f⟩,d⟩ := y
  change a<27 ∧ b<27 ∧ 0≤e at hx
  change a'<27 ∧ b'<27 ∧ 0≤f at hy
  have hs : 27*a+a'=27*i.val+k.val ↔ a=i.val ∧ a'=k.val := by omega
  have ht : 27*b+b'=27*j.val+l.val ↔ b=j.val ∧ b'=l.val := by omega
  change (if (27*a+a'=27*i.val+k.val ∧ 27*b+b'=27*j.val+l.val) then atomJet (e+f) (c*d) else zero) =
    prod (if a=i.val ∧ b=j.val then atomJet e c else zero)
      (if a'=k.val ∧ b'=l.val then atomJet f d else zero)
  by_cases x : a=i.val ∧ b=j.val <;> by_cases y : a'=k.val ∧ b'=l.val
  · rw [if_pos (by omega),if_pos x,if_pos y,atom_prod e f c d hx.2.2 hy.2.2]
  · rw [if_neg (by omega),if_pos x,if_neg y]; simp [prod,zero]
  · rw [if_neg (by omega),if_neg x,if_pos y]; simp [prod,zero]
  · rw [if_neg (by omega),if_neg x,if_neg y]; rfl

private theorem fold_entries {α : Type} (xs : List α) (ins : Hist → α → Hist)
    (f : α → Jet) (out : Hist) (i j : Nat)
    (step : ∀ r∈xs, ∀ acc, read (ins acc r) i j=plus (read acc i j) (f r)) :
    read (xs.foldl ins out) i j = plus (read out i j) (sum xs f) := by
  induction xs generalizing out with
  | nil => simp [sum,plus,zero]
  | cons a xs ih =>
    rw [List.foldl_cons,ih _ (fun r hr => step r (by simp [hr])),step a (by simp),sum]
    simp only [plus,Jet.mk.injEq]; omega

private theorem collate_jet (h : Hist) (i k j l : Fin 27) (out : Hist)
    (valid : ∀ r∈h.toList, bounded r) :
    read (collate h out) (27*i.val+k.val) (27*j.val+l.val) =
      plus (read out (27*i.val+k.val) (27*j.val+l.val))
        (prod (localJet h i j) (localJet h k l)) := by
  unfold collate localJet
  rw [sum_left]
  apply fold_entries
  intro x hx acc
  obtain ⟨⟨a,b,e⟩,c⟩ := x
  rw [sum_right]
  apply fold_entries
  intro y hy acc
  obtain ⟨⟨a',b',f⟩,d⟩ := y
  exact (insert_jet acc (combine ((a,b,e),c) ((a',b',f),d)) _ _).trans
    (congrArg (plus _) (combined_term i k j l _ _ (valid _ hx) (valid _ hy)))

theorem product_jet (p : Piece) (i k j l : Fin 27)
    (valid : ∀ a∈(byBoundary p).toList, ∀ r∈a.2.toList,bounded r) :
    read (product p) (27*i.val+k.val) (27*j.val+l.val) =
      sum (byBoundary p).toList (fun (_,h) => prod (localJet h i j) (localJet h k l)) := by
  unfold product
  have h := fold_entries (byBoundary p).toList (fun out r => collate r.2 out)
    (fun (_,h) => prod (localJet h i j) (localJet h k l)) ∅ (27*i.val+k.val) (27*j.val+l.val)
    (fun r hr acc => collate_jet _ _ _ _ _ _ (valid r hr))
  apply h.trans
  simp [read,plus]

private theorem key_sum_none (xs : List Entry) (key : Nat×Nat×Int)
    (h : ∀ x∈xs,x.1≠key) : (xs.map (fun r => if r.1=key then r.2 else 0)).sum=0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [h a (by simp),ih (fun r hr => h r (by simp [hr]))]

private theorem key_sum_some (xs : List Entry) (key : Nat×Nat×Int) (v : Int)
    (hu : xs.Pairwise (fun a b => a.1≠b.1)) (h : (key,v)∈xs) :
    (xs.map (fun r => if r.1=key then r.2 else 0)).sum=v := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    obtain ⟨distinct,tail⟩ := List.pairwise_cons.mp hu
    rcases List.mem_cons.mp h with he|hrest
    · subst a; simp [key_sum_none xs key (fun r hr => Ne.symm (distinct r hr))]
    · have first := distinct _ hrest
      simp [first,ih tail hrest]

theorem hist_key_sum (x : Hist) (key : Nat×Nat×Int) :
    (x.toList.map (fun r => if r.1=key then r.2 else 0)).sum=x.getD key 0 := by
  cases he : x[key]? with
  | none =>
    have hn : ∀ a∈x.toList,a.1≠key := by
      rintro ⟨i,b⟩ hi e; change i=key at e; subst i
      have hv := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hi; simp_all
    simp [key_sum_none _ _ hn,Std.HashMap.getD_eq_getD_getElem?,he]
  | some v =>
    have h : x.toList.Pairwise (fun a b => a.1≠b.1) := by
      have h := x.distinct_keys
      rw [←Std.HashMap.map_fst_toList_eq_keys,List.pairwise_map] at h
      simpa using h
    have mem := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr he
    simp [key_sum_some _ _ _ h mem,Std.HashMap.getD_eq_getD_getElem?,he]

private theorem get_components {α : Type} (l : List α) (f : α→Jet) :
    sum l f = ⟨(l.map (fun a => (f a).1)).sum,(l.map (fun a => (f a).2)).sum,
      (l.map (fun a => (f a).3)).sum⟩ := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [sum,ih,plus,List.sum_cons,List.map_cons]

theorem local_get (h : Hist) (i j : Nat) : localJet h i j=read h i j := by
  unfold localJet
  rw [get_components]
  have fields (r : Entry) :
      (term i j r).1=(if r.1=(i,j,(0:Int)) then r.2 else 0) ∧
      (term i j r).2=(if r.1=(i,j,(1:Int)) then r.2 else 0) ∧
      (term i j r).3=(if r.1=(i,j,(2:Int)) then r.2 else 0) := by
    obtain ⟨⟨u,v,e⟩,a⟩:=r
    by_cases hu : u=i <;> by_cases hv : v=j <;> simp [term,atomJet,zero,hu,hv]
  simp only [funext (fun r => (fields r).1),funext (fun r => (fields r).2.1),
    funext (fun r => (fields r).2.2),hist_key_sum,read]

end MuThree.StripMass.LocalMoments
