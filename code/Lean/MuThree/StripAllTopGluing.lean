import MuThree.StripAllTopCircuit
import MuThree.StripLocalMoments

/-! Actual composition law for the finite three-wire cut, including the
fixed upper and lower pieces of the clockwise boundary. -/
namespace MuThree.StripMass.Circuits
open WebMu WebMu.Revised WebMu.Revised.Bar WebMu.Revised.Algebra

def coordinate {s t : Signs} (f : Circuit s t) (a b : WebMu.Word) : Poly :=
  ofList ((evalSparse f a).getD b [])

def fixed_middle {top bot s t : Signs} (f : Circuit s t) :
    Circuit (top++(s++bot)) (top++(t++bot)) := .tensor (.identity top) (.tensor f (.identity bot))

theorem middle_kernel (R : BarReferences) (A : AtomicCoordinates R)
    (top bot s t : Signs) (f : Circuit s t) (a u b v i o : WebMu.Word)
    (ha : validWord top.length a=true) (hu : validWord top.length u=true)
    (hb : validWord bot.length b=true) (hv : validWord bot.length v=true)
    (hi : validWord s.length i=true) (ho : validWord t.length o=true) :
    coordinate (fixed_middle (top:=top) (bot:=bot) f) (a++(i++b)) (u++(o++v)) =
      if a=u ∧ b=v then coordinate f i o else 0 := by
  have la := ((Bar.validWord_iff _ _).mp ha).1
  have li := ((Bar.validWord_iff _ _).mp hi).1
  have lu := ((Bar.validWord_iff _ _).mp hu).1
  have lo := ((Bar.validWord_iff _ _).mp ho).1
  change ofList ((tensorProduct (evalSparse (.identity top) ((a++(i++b)).take top.length))
    (evalSparse (.tensor f (.identity bot)) ((a++(i++b)).drop top.length))).getD (u++(o++v)) []) = _
  rw [List.take_left' la,List.drop_left' la,tensorProduct_split _ _ _ _ _ (A.circuit_matrix _ _ ha).1 lu]
  change _ * ofList ((tensorProduct (evalSparse f ((i++b).take s.length))
    (evalSparse (.identity bot) ((i++b).drop s.length))).getD (o++v) []) = _
  rw [List.take_left' li,List.drop_left' li,tensorProduct_split _ _ _ _ _ (A.circuit_matrix _ _ hi).1 lo]
  rw [realization_eval_identity,realization_eval_identity]
  by_cases h1 : a=u <;> by_cases h2 : b=v <;> simp [h1,h2,coordinate]

private theorem matching_sum (xs : List WebMu.Word) (hn : xs.Nodup) (s : WebMu.Word)
    (hs : s∈xs) (f : WebMu.Word → Poly) :
    total xs (fun j => if j=s then f j else 0) = f s := by
  have h (j : WebMu.Word) : (if j=s then f j else 0)=(if j=s then f s else 0) := by
    by_cases e : j=s <;> simp [e]
  rw [show (fun j => if j=s then f j else 0) = _ from funext h,total_delta _ hn,if_pos hs]

/-- Restrict a sum over all boundary words to the free seam. The fixed
external words can have arbitrary length, including zero. -/
theorem restrict_to_seam (top mid bot : Nat) (u v : WebMu.Word)
    (hu : validWord top u=true) (hv : validWord bot v=true) (f : WebMu.Word → Poly) :
    total (completeWords (top+(mid+bot))) (fun w =>
      if w.take top = u ∧ (w.drop top).drop mid = v then f ((w.drop top).take mid) else 0) =
    total (completeWords mid) f := by
  let all := completeWords (top+(mid+bot))
  let seam := completeWords mid
  have tu := ((Bar.validWord_iff _ _).mp hu).1
  have point (w : WebMu.Word) (hw : w∈all) :
      (if w.take top=u ∧ (w.drop top).drop mid=v then f ((w.drop top).take mid) else 0) =
      total seam (fun j => if w=u++(j++v) then f j else 0) := by
    have hw' := (completeWords_mem _ _).mp hw
    have cut1 := Strip.valid_split top (mid+bot) w hw'
    have cut2 := Strip.valid_split mid bot (w.drop top) cut1.2
    let a := (w.drop top).take mid
    have ha : a∈seam := (completeWords_mem _ _).mpr cut2.1
    have split : w=w.take top++(a++(w.drop top).drop mid) := by
      unfold a; rw [List.take_append_drop,List.take_append_drop]
    by_cases present : w.take top=u ∧ (w.drop top).drop mid=v
    · rw [if_pos present]
      have epos : w=u++(a++v) := by simpa only [present.1,present.2] using split
      have test (j : WebMu.Word) : (w=u++(j++v)) ↔ j=a := by rw [epos]; simp [eq_comm]
      simp only [test]
      exact (matching_sum seam (completeWords_nodup _) a ha f).symm
    · rw [if_neg present]
      symm
      apply total_eq_zero_of_each
      intro j hj
      have lj := ((Bar.validWord_iff _ _).mp ((completeWords_mem _ _).mp hj)).1
      have no : w≠u++(j++v) := by
        intro e; subst w; exact present ⟨List.take_left' tu,by rw [List.drop_left' tu,List.drop_left' lj]⟩
      simp [no]
  rw [total_congr_mem _ _ _ point]
  rw [total_swap]
  apply total_congr_mem
  intro j hj
  have valid := (completeWords_mem mid j).mp hj
  have both := validWord_append_local hu (validWord_append_local valid hv)
  exact (total_delta _ (completeWords_nodup _) _ _).trans (if_pos ((completeWords_mem _ _).mpr both))

/-- Genuine signed spider coordinates of the composite: all glued seam
words occur exactly once, with the untouched exterior in its original order. -/
theorem splice_coordinate (R : BarReferences) (A : AtomicCoordinates R)
    {src top seam bot target : Signs} (outer : Circuit src (top++(seam++bot)))
    (inner : Circuit seam target) (a u b v : WebMu.Word)
    (ha : validWord src.length a=true) (hu : validWord top.length u=true)
    (hb : validWord target.length b=true) (hv : validWord bot.length v=true) :
    coordinate (insert outer inner) a (u++(b++v)) =
      total (completeWords seam.length) (fun j =>
        coordinate inner j b * coordinate outer a (u++(j++v))) := by
  let N := top.length+(seam.length+bot.length)
  let mid := fixed_middle (top:=top) (bot:=bot) inner
  have sup : Supported N (evalSparse outer a) := by
    simpa [N] using (A.circuit_matrix outer a ha).1
  change ofList ((bindSparse (evalSparse outer a) (evalSparse mid)).getD (u++(b++v)) [])=_
  rw [bindSparse_poly,weighted_sparse_reindex _ (completeWords N) (completeWords_nodup _)
    (fun w hw => (completeWords_mem _ _).mpr (sup _ hw))
    (fun w => ofList ((evalSparse mid w).getD (u++(b++v)) []))]
  rw [←restrict_to_seam top.length seam.length bot.length u v hu hv]
  apply total_congr_mem
  intro w hw
  have h := (completeWords_mem _ _).mp hw
  have p := Strip.valid_split top.length (seam.length+bot.length) w h
  have q := Strip.valid_split seam.length bot.length (w.drop top.length) p.2
  let pref := w.take top.length
  let c := (w.drop top.length).take seam.length
  let suff := (w.drop top.length).drop seam.length
  have split : pref++(c++suff)=w := by
    unfold pref c suff; rw [List.take_append_drop,List.take_append_drop]
  have K := middle_kernel R A top bot seam target inner pref u suff v c b p.1 hu q.2 hv q.1 hb
  rw [split] at K
  change coordinate mid w (u++(b++v))*coordinate outer a w=
    if pref=u ∧ suff=v then coordinate inner c b*coordinate outer a (u++(c++v)) else 0
  rw [show coordinate mid w (u++(b++v)) = _ from K]
  by_cases exactCut : pref=u ∧ suff=v
  · have e : u++(c++v)=w := by simpa [exactCut.1,exactCut.2] using split
    simp [exactCut,e]
  · simp [exactCut]

/-- The literal homogeneous all-top cell is the transfer at every interior
join, including the two preserved lower letters. -/
theorem signed_recursion (R : BarReferences) (A : AtomicCoordinates R) (k : Nat)
    (a u b v : WebMu.Word) (ha : validWord 3 a=true) (hu : validWord 4 u=true)
    (hb : validWord (inside k).length b=true) (hv : validWord 2 v=true) :
    coordinate (signedTail (k+1)) a (u++(b++v)) =
    total (completeWords 3) (fun j => coordinate (signedTail k) j b *
      coordinate (web cellData) a (u++(j++v))) :=
  splice_coordinate R A (top:=midTop) (seam:=west) (bot:=midBottom) (web cellData)
    (signedTail k) a u b v ha hu hb hv

theorem closed_recursion (R : BarReferences) (A : AtomicCoordinates R) (k : Nat)
    (u b v : WebMu.Word) (hu : validWord 5 u=true) (hb : validWord (inside k).length b=true)
    (hv : validWord 3 v=true) :
    coordinate (signed k) [] (u++(b++v)) =
    total (completeWords 3) (fun j => coordinate (signedTail k) j b *
      coordinate (web leftData) [] (u++(j++v))) :=
  splice_coordinate R A (top:=leftTop) (seam:=west) (bot:=leftBottom) (web leftData)
    (signedTail k) [] u b v (by decide) hu hb hv

end MuThree.StripMass.Circuits
