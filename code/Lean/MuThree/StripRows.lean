import MuThree.StripLocalMoments

/-! Sparse contraction in CA.1–CA.2 is the ordinary matrix product of
the first three polynomial coefficients. This equality holds for every
integer-valued input column, independently of the family or table. -/
set_option maxRecDepth 10000
namespace MuThree.StripMass.Rows
open MuThree.StripMass.Norm MuThree.StripMoments MuThree.StripMass.LocalMoments

abbrev Row := List (Fin 729 × Nat × Int)
def rowJet (r : Row) (j : Fin 729) : Jet :=
  sum r (fun (k,e,a) => if k=j then atomJet e a else zero)

private def put (rs : Array Row) (entry : Entry) : Array Row :=
  let ((i,j,e),a):=entry
  if h : i<729 ∧ j<729 ∧ 0≤e then
    rs.set! i ((⟨j,h.2.1⟩,e.toNat,a)::rs[i]!)
  else rs

private theorem size_put (rs : Array Row) (x : Entry) : (put rs x).size=rs.size := by
  obtain ⟨⟨i,j,e⟩,a⟩:=x; simp only [put]; split <;> simp

private theorem put_jet (rs : Array Row) (len : rs.size=729) (x : Entry) (i j : Fin 729) :
    rowJet (put rs x)[i.val]! j=plus (rowJet rs[i.val]! j) (term i j x) := by
  obtain ⟨⟨u,v,e⟩,a⟩:=x
  have hi : i.val<rs.size := by omega
  have hv : ∀ m : Fin 729, m.val<729 := fun m => m.isLt
  by_cases q : u<729 ∧ v<729 ∧ 0≤e
  · simp only [put,dif_pos q]
    have hi' : i.val<(rs.set! u ((⟨v,q.2.1⟩,e.toNat,a)::rs[u]!)).size := by simpa using hi
    let val : Row := (⟨v,q.2.1⟩,e.toNat,a)::rs[u]!
    have update : (rs.set! u val)[i.val]! = if u=i.val then val else rs[i.val]! := by
      rw [getElem!_pos (rs.set! u val) i.val hi',getElem!_pos rs i.val hi]
      exact Array.getElem_setIfInBounds hi
    rw [update]
    by_cases hu : u=i.val
    · subst u
      simp only [if_pos rfl]
      change plus (if (⟨v,q.2.1⟩:Fin 729)=j then atomJet (e.toNat:Int) a else zero) (rowJet rs[i.val]! j)=_
      have ve : (⟨v,q.2.1⟩:Fin 729)=j ↔ v=j.val := Fin.ext_iff
      simp only [ve,Int.toNat_of_nonneg q.2.2,term,true_and]
      by_cases v=j.val <;> simp_all [plus,Jet.mk.injEq] <;> omega
    · rw [if_neg hu]
      simp [term,hu,plus,zero]
  · simp only [put,dif_neg q]
    by_cases matchIJ : u=i.val ∧ v=j.val
    · obtain ⟨rfl,rfl⟩:= matchIJ
      have he : e<0 := by have := i.isLt; have := j.isLt; omega
      simp [term,atomJet,plus,show e≠0 by omega,show e≠1 by omega,show e≠2 by omega]
    · simp [term,matchIJ,plus,zero]

theorem perm_sum {α : Type} {l m : List α} (f : α→Jet) (h : l.Perm m) : sum l f=sum m f := by
  induction h with
  | nil => rfl
  | cons a h ih => simp [sum,ih]
  | swap a b l => simp [sum,plus,Jet.mk.injEq]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem row_lookup (h : Hist) (i j : Fin 729) : rowJet (rowsOf h)[i.val]! j=read h i j := by
  have accumulate (entries : List Entry) (rs : Array Row) (len : rs.size=729) :
      rowJet (entries.foldl put rs)[i.val]! j=plus (rowJet rs[i.val]! j) (sum entries (term i j)) := by
    induction entries generalizing rs with
    | nil => simp [sum,plus,zero]
    | cons x xs ih =>
      rw [List.foldl_cons,ih _ ((size_put _ _).trans len),put_jet rs len x i j,sum]
      simp only [plus,Jet.mk.injEq]; omega
  change rowJet ((ordered h).foldl put (Array.replicate 729 []))[i.val]! j=_
  rw [accumulate _ _ (by simp)]
  have empty : (Array.replicate 729 ([]:Row))[i.val]! = [] := by
    rw [getElem!_pos _ _ (by simpa using i.isLt)]; simp
  unfold ordered; rw [empty,perm_sum _ (List.mergeSort_perm _ _)]
  change plus zero (localJet h i j)=_
  simp [plus,zero,local_get]

def columnJet (x : Column) (j : Fin 729) : Jet := ⟨x (j,0),x (j,1),x (j,2)⟩


def operator (r : Row) (x : Column) : Jet :=
  sum r (fun (j,e,a) => prod (atomJet e a) (columnJet x j))

def contribution (j : Fin 729) (e : Nat) (a : Int) (x : Column) (d : Fin 3) :=
  if h : e≤d.val then a*x (j,⟨d.val-e,by omega⟩) else 0

theorem contribution_jet (j : Fin 729) (e : Nat) (a : Int) (x : Column) :
    (⟨contribution j e a x 0,contribution j e a x 1,contribution j e a x 2⟩:Jet)=
      prod (atomJet e a) (columnJet x j) := by
  rcases show e=0 ∨ e=1 ∨ e=2 ∨ 3≤e by omega with rfl|rfl|rfl|big
  · simp [contribution,prod,atomJet,columnJet]
  · simp [contribution,prod,atomJet,columnJet]
  · simp [contribution,prod,atomJet,columnJet]
  · have ez : (e:Int)≠0 := by omega
    have eo : (e:Int)≠1 := by omega
    have et : (e:Int)≠2 := by omega
    simp [contribution,prod,atomJet,columnJet,ez,eo,et,show e≠0 by omega,show ¬e≤0 by omega,show ¬e≤1 by omega,show ¬e≤2 by omega]

theorem apply_rows_jet (rs : Array Row) (x : Column) (i : Fin 729) :
    columnJet (applyRows rs x) i=operator rs[i.val]! x := by
  let r:=rs[i.val]!
  let c (d : Fin 3) (t : Fin 729×Nat×Int) := contribution t.1 t.2.1 t.2.2 x d
  change (⟨(r.map (c 0)).sum,(r.map (c 1)).sum,(r.map (c 2)).sum⟩:Jet)=operator r x
  generalize r = rr
  induction rr with
  | nil => rfl
  | cons t rr ih =>
    rw [operator,sum]
    simp only [List.map_cons,List.sum_cons]
    obtain ⟨j,e,a⟩:=t
    change plus ⟨contribution j e a x 0,contribution j e a x 1,contribution j e a x 2⟩
      ⟨(rr.map (c 0)).sum,(rr.map (c 1)).sum,(rr.map (c 2)).sum⟩=_
    rw [ih,contribution_jet]; rfl

private theorem empty_sum {α : Type} (xs : List α) : sum xs (fun _ => zero)=zero := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [sum,ih]; rfl

theorem delta_sum {α : Type} [DecidableEq α] (xs : List α) (hn : xs.Nodup) (q : α)
    (f : α→Jet) : sum xs (fun j => if j=q then f j else zero)=if q∈xs then f q else zero := by
  induction xs with
  | nil => simp [sum]
  | cons a xs ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp hn
    by_cases eq : a=q
    · subst a; rw [sum,ih rest]; simp [fresh,plus,zero]
    · rw [sum,ih rest]; simp [eq,Ne.symm eq,plus,zero]

theorem ranges_distinct (N : Nat) : (List.finRange N).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  simp [List.getElem_finRange,Fin.ext_iff]; omega

theorem operator_row_sum (r : Row) (x : Column) : operator r x=
    sum (List.finRange 729) (fun j => prod (rowJet r j) (columnJet x j)) := by
  unfold rowJet
  simp only [sum_left]
  rw [exchange]
  apply sum_eq
  rintro ⟨j,e,a⟩ _
  have term (k : Fin 729) : prod (if j=k then atomJet e a else zero) (columnJet x k) =
      if k=j then prod (atomJet e a) (columnJet x k) else zero := by
    by_cases eq : k=j <;> simp [eq,Ne.symm,prod,zero]
  simp only [term]
  have mem : j∈List.finRange 729 := List.mem_ofFn.mpr ⟨j,rfl⟩
  rw [delta_sum _ (ranges_distinct _) j,if_pos mem]

theorem rows_are_matrix_product (h : Hist) (x : Column) (i : Fin 729) :
    columnJet (applyRows (rowsOf h) x) i =
      sum (List.finRange 729) (fun j => prod (read h i j) (columnJet x j)) := by
  simp only [apply_rows_jet,operator_row_sum,row_lookup]


end MuThree.StripMass.Rows
