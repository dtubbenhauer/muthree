import MuThree.StripMassMarkings

/-! Full-degree contraction, its support at arbitrary marks, and restriction to
the computed degrees. The local doubled tables now retain **all** exponents
and come from enumerating every pair of colorings with matching exterior
pigments. Truncating intermediate products at two is proved valid here. -/
namespace MuThree.StripMass.Full
open MuThree.StripMass MuThree.StripMass.Norm
open MuThree.StripMass.Markings (Mark)

abbrev Rows := Array (List (Fin 729 × Nat × Int))
abbrev Col := Fin 729 → Int → Int

def poly (v : Col) := ∀ i d, d<0 → v i d=0
def project (v : Col) : Column := fun (i,d) => v i (d.val:Int)
def act (rows : Rows) (v : Col) : Col := fun i d =>
  (rows[i.val]!.map (fun (j,e,a) => a*v j (d-(e:Int)))).sum

def valid (h : Hist) := h.toList.all (fun ((i,j,e),_) => i<729 && j<729 && 0≤e)

theorem local_support :
    valid Norm.singleH=true ∧ valid Norm.leftH=true ∧
    valid (product middleCell)=true ∧ valid (product middleBT)=true ∧
    valid Norm.rightH=true ∧ valid Markings.bottomRight=true := by native_decide

private theorem sum_zero {α : Type} (xs : List α) (f : α → Int) (h : ∀ a∈xs,f a=0) :
    (xs.map f).sum=0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [h a (by simp),ih (fun x hx => h x (by simp [hx]))]

theorem act_poly (rows : Rows) (v : Col) (h : poly v) : poly (act rows v) := by
  intro i d hd; unfold act; apply sum_zero; rintro ⟨j,e,a⟩ _
  simp [h j (d-(e:Int)) (by omega)]

theorem three_degrees (rows : Rows) (v : Col) (h : poly v) :
    project (act rows v)=applyRows rows (project v) := by
  funext (i,d)
  simp only [project,act,applyRows]
  apply congrArg List.sum
  apply List.map_congr_left; rintro ⟨j,e,a⟩ _
  by_cases he : e≤d.val
  · simp [he,Int.ofNat_sub he]
  · simp [he,h j (d.val-e) (by omega)]

def vacuum : Col := fun i d => if i.val=0 ∧ d=0 then 1 else 0

theorem vacuum_poly : poly vacuum := by
  intro i d hd; simp [vacuum,show d≠0 by omega]

def row : Mark → Rows | .top => matrixRows | .bottom => Markings.bottomRows

def last : Mark → Rows
  | .top => rowsOf Norm.rightH
  | .bottom => rowsOf Markings.bottomRight

def suff (m : Mark) : List Mark → Col
  | [] => act (last m) vacuum
  | a::rest => act (row a) (suff m rest)

theorem suff_poly (m : Mark) (ms : List Mark) : poly (suff m ms) := by
  induction ms with
  | nil => exact act_poly _ _ vacuum_poly
  | cons a ms ih => exact act_poly _ _ ih

theorem actual_right (m : Mark) :
    ∀ i : Fin 729, project (act (last m) vacuum) (i,0)=Markings.terminal m i := by
  cases m <;> native_decide

private theorem zero_congr (rows : Rows) (v w : Column)
    (h : ∀ i, v (i,0) = w (i,0)) (i : Fin 729) :
    applyRows rows v (i,0) = applyRows rows w (i,0) := by
  simp only [applyRows]; apply congrArg List.sum; apply List.map_congr_left
  rintro ⟨j,e,a⟩ _
  cases e with
  | zero => simp [h j]
  | succ e => simp

theorem suffix_zero (m : Mark) (ms : List Mark) (i : Fin 729) :
    project (suff m ms) (i,0) = Markings.suffix m ms i := by
  induction ms generalizing i with
  | nil => exact actual_right m i
  | cons a ms ih =>
    rw [suff,three_degrees _ _ (suff_poly _ _)]
    exact zero_congr (row a) (project (suff m ms)) (fun (j,_) => Markings.suffix m ms j) ih i

/-- Contract the final vector against the full left cap. Its entries at all
indices and degrees are enumerated by the same colored two-layer fragment. -/
def fullClose (left : Hist) (v : Col) (d : Int) :=
  ((ordered left).map (fun ((_,i,e),a) =>
    if h : i<729 ∧ 0≤e then a*v ⟨i,h.1⟩ (d-e) else 0)).sum

theorem fullClose_poly (l : Hist) (v : Col) (h : poly v) (d : Int) (hd : d<0) :
    fullClose l v d=0 := by
  unfold fullClose
  apply sum_zero; rintro ⟨⟨_,i,e⟩,a⟩ _
  by_cases hi : i<729 ∧ 0≤e
  · have hz := h ⟨i,hi.1⟩ (d-e) (by omega)
    simp [hi,hz]
  · simp [hi]

theorem fullClose_project (l : Hist) (v : Col) (h : poly v) (d : Fin 3) :
    fullClose l v d.val = closeWith l d (project v) := by
  unfold fullClose closeWith
  apply congrArg List.sum; apply List.map_congr_left; rintro ⟨⟨_,i,e⟩,a⟩ _
  by_cases hi : i<729 ∧ 0≤e
  · by_cases he : e≤d.val
    · have hc : 0≤(d.val:Int)-e := by omega
      have eq : ((d.val-e.toNat:Nat):Int)=(d.val:Int)-e := by omega
      simp [hi.1,hi.2,he,project,eq]
    · have hz := h ⟨i,hi.1⟩ ((d.val:Int)-e) (by omega)
      simp [hi.1,hi.2,he,hz]
  · simp [hi,show ¬(i<729 ∧ 0≤e ∧ e≤d.val) by omega]

def normalized (m : Mark) (ms : List Mark) (d : Int) :=
  fullClose Norm.leftH (suff m ms) d

/-- Vanishing in every negative normalized degree and leading coefficient two
for every sequence of joins of every length ≥1. -/
theorem all_markings (m : Mark) (ms : List Mark) :
    (∀ d : Int, d<0 → normalized m ms d=0) ∧ normalized m ms 0=2 := by
  constructor
  · exact fullClose_poly _ _ (suff_poly m ms)
  · rw [normalized,show (0:Int) = ((0:Fin 3).val:Int) from rfl,
      fullClose_project _ _ (suff_poly m ms)]
    change closeWith Norm.leftH 0 _=2
    have H : ∀ i, project (suff m ms) (i,0)=Markings.leading i :=
      fun i => (suffix_zero m ms i).trans (congrFun (Markings.same_suffix m ms) i)
    unfold closeWith
    have M := Markings.left_count
    change closeWith Norm.leftH 0 (fun (i,_) => Markings.leading i)=2 at M
    rw [←M]
    unfold closeWith
    apply congrArg List.sum; apply List.map_congr_left; rintro ⟨⟨_,i,e⟩,a⟩ _
    by_cases hi : i<729 ∧ 0≤e ∧ e≤(0:Int)
    · have he : e=0 := by omega
      subst e
      simpa [hi.1] using congrArg (a*·) (H ⟨i,hi.1⟩)
    · simp [hi]

theorem top_right_three :
    ∀ i : Fin 729, ∀ d : Fin 3, project (act (last .top) vacuum) (i,d)=Norm.r (i,d) := by
  native_decide

theorem top_suffix_three (k : Nat) :
    project (suff .top (List.replicate k .top))=Norm.it k Norm.r := by
  induction k with
  | zero => funext (i,d); exact top_right_three i d
  | succ k ih =>
    rw [List.replicate_succ,suff,three_degrees _ _ (suff_poly _ _),ih]; rfl

/-- The full, untruncated squared-coordinate Laurent contraction on k+2
flowers gives the manuscript's second coefficient. -/
theorem all_top_second (k : Nat) :
    normalized .top (List.replicate k .top) 2=169*3^k+19*((k:Int)+2)+2 := by
  rw [normalized,show (2:Int)=((2:Fin 3).val:Int) from rfl,
    fullClose_project _ _ (suff_poly _ _),top_suffix_three]
  exact (Norm.all_top_norm k).2

end MuThree.StripMass.Full
