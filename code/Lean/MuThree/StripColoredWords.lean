import MuThree.StripRows
import MuThree.StripAllTopCoordinates

/-! Group the complete all-top two-layer pigment calculation by genuine
exterior words, retaining independent triples at every interior seam. -/
namespace MuThree.StripMass.ColoredWords
open MuThree.StripMass.Norm MuThree.StripMoments MuThree.StripMass.LocalMoments
open MuThree.StripMass.Circuits MuThree.StripMass.Rows

def pair (i j : Fin 27) : Fin 729 := ⟨27*i.val+j.val,by omega⟩
def states := List.finRange 27

private theorem sum_append {α : Type} (xs ys : List α) (f : α→Jet) :
    sum (xs++ys) f=plus (sum xs f) (sum ys f) := by
  induction xs with
  | nil => simp [sum,plus,zero]
  | cons a xs ih => rw [List.cons_append,sum,ih,sum]; simp [plus,Jet.mk.injEq]; omega

theorem sum_map {α β : Type} (xs : List α) (g : α→β) (f : β→Jet) :
    sum (xs.map g) f=sum xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.map_cons,sum,ih,sum]

private theorem sum_flatMap {α β : Type} (xs : List α) (g : α→List β) (f : β→Jet) :
    sum (xs.flatMap g) f=sum xs (fun x => sum (g x) f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.flatMap_cons,sum_append,ih,sum]

theorem pair_sum (f : Fin 729→Jet) :
    sum (List.finRange 729) f=sum states (fun i => sum states (fun j => f (pair i j))) := by
  have h : states.flatMap (fun i => states.map (pair i))=List.finRange 729 := by native_decide
  rw [←h,sum_flatMap]; simp only [sum_map]

def good (p : Piece) := (byBoundary p).toList.all (fun (_,h) => h.toList.all
  (fun ((i,j,e),_) => i<27 && j<27 && 0≤e))

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem bounded_fragments (f : Frag) : good (fragment f)=true := by cases f <;> native_decide

def entryJet (p : Piece) (z : Nat) (i j : Fin 27) := read ((byBoundary p).getD z ∅) i j
def layer (p : Piece) : Layer (Fin 27) Nat :=
  ⟨(byBoundary p).toList.map Prod.fst,entryJet p,entryJet p⟩

theorem gram (p : Piece) (hp : good p=true) (i k j l : Fin 27) :
    sum (layer p).alphabet (fun z => prod (entryJet p z i j) (entryJet p z k l)) =
      read (product p) (pair i k) (pair j l) := by
  have valid : ∀ a∈(byBoundary p).toList,∀ r∈a.2.toList,bounded r := by
    rintro ⟨z,h⟩ hm ⟨⟨u,v,e⟩,a⟩ hterm
    have a := List.all_eq_true.mp (List.all_eq_true.mp hp (z,h) hm) _ hterm
    simpa [bounded,and_assoc] using a
  unfold pair; rw [product_jet p i k j l valid]
  unfold layer; rw [sum_map]
  apply sum_eq; rintro ⟨z,h⟩ hm
  have lookup := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hm
  simp [entryJet,Std.HashMap.getD_eq_getD_getElem?,lookup,local_get]

def one : Jet := ⟨1,0,0⟩
def boundaryState (i : Fin 27) := if i=0 then one else zero

private theorem prod_one (x : Jet) : prod x one=x := by cases x; simp [prod,one]
private theorem prod_zero (x : Jet) : prod x zero=zero := by simp [prod,zero]
private theorem prod_both (i j : Fin 27) : prod (boundaryState i) (boundaryState j) =
    if i=0 ∧ j=0 then one else zero := by
  by_cases a : i=0 <;> by_cases b : j=0 <;> simp [boundaryState,a,b,prod,one,zero]

theorem right_end (i k : Fin 27) :
    mixed states boundaryState boundaryState [layer rightCap] i k = columnJet r (pair i k) := by
  simp only [mixed]
  change sum states (fun j => sum states (fun l => prod
    (sum (layer rightCap).alphabet (fun z => prod (entryJet rightCap z i j) (entryJet rightCap z k l)))
    (prod (boundaryState j) (boundaryState l))))=_
  simp only [gram rightCap (bounded_fragments .right),prod_both]
  have take (j l : Fin 27) :
      prod (read (product rightCap) (pair i k) (pair j l)) (if j=0 ∧ l=0 then one else zero)=
      if j=0 then (if l=0 then read (product rightCap) (pair i k) (pair j l) else zero) else zero := by
    by_cases a : j=0 <;> by_cases b : l=0 <;> simp [a,b,prod_one,prod_zero]
  simp only [take]
  have mem : (0:Fin 27)∈states := List.mem_ofFn.mpr ⟨0,rfl⟩
  have takeInner (j : Fin 27) : sum states (fun l => if j=0 then
      (if l=0 then read (product rightCap) (pair i k) (pair j l) else zero) else zero) =
      if j=0 then read (product rightCap) (pair i k) (pair j 0) else zero := by
    by_cases h : j=0
    · simp only [if_pos h]; rw [delta_sum states (ranges_distinct _) 0,if_pos mem]
    · simp only [if_neg h]; generalize states=ss; induction ss with
      | nil => rfl
      | cons a ss ih => rw [sum,ih]; rfl
  rw [funext takeInner,delta_sum states (ranges_distinct _) 0,if_pos mem]; rfl

def pieces (n : Nat) := List.replicate n (layer middleCell) ++ [layer rightCap]

theorem square_suffix (n : Nat) (i k : Fin 27) :
    mixed states boundaryState boundaryState (pieces n) i k=columnJet (it n r) (pair i k) := by
  induction n generalizing i k with
  | zero => exact right_end i k
  | succ n ih =>
    change mixed states boundaryState boundaryState (layer middleCell::pieces n) i k=
      columnJet (applyRows (rowsOf (product middleCell)) (it n r)) (pair i k)
    rw [mixed,rows_are_matrix_product,pair_sum]
    simp only [ih]
    apply sum_eq; intro a _; apply sum_eq; intro b _
    exact congrArg (fun t => prod t (columnJet (it n r) (pair a b)))
      (gram middleCell (bounded_fragments .cell) i k a b)

end MuThree.StripMass.ColoredWords
