import MuThree.StripWordChart

/-! Reinsert all valid exterior labels, including the zero coordinates
omitted by the sparse transfer, before taking the global word moments. -/
set_option Elab.async false
set_option maxRecDepth 10000
namespace MuThree.StripMass.ColoredWords
open MuThree.StripMoments MuThree.StripMass.Circuits MuThree.StripMass.Rows
open MuThree.StripMass.LocalMoments MuThree.StripMass.Norm
attribute [local irreducible] Norm.byBoundary Matching.mixedTransfer transfer

private theorem extend_sum {A : Type} [DecidableEq A] (short all : List A)
    (hs : short.Nodup) (ha : all.Nodup) (sub : ∀a∈short,a∈all)
    (g : A→Jet) (vanish : ∀a∈all,a∉short → g a=zero) : sum all g=sum short g := by
  let weight (a b : A) : Jet := if b=a then g b else zero
  have rows (a : A) (ina : a∈all) : g a=sum short (weight a) := by
    change g a=sum short (fun b=> if b=a then g b else zero)
    rw [delta_sum short hs a]
    by_cases k : a∈short
    · rw [if_pos k]
    · rw [if_neg k]; exact vanish a ina k
  rw [sum_eq all rows,exchange]
  apply sum_eq
  intro j hj
  have turn (a : A) : weight a j=if a=j then g a else zero := by by_cases eq : a=j <;> simp [weight,eq,Ne.symm]
  rw [funext turn,delta_sum all ha j,if_pos (sub j hj)]

def fullCodes (f : Frag) := List.range (3^(diagram f).free.length)
def expand (f : Frag) (x : Layer (Fin 27) Nat) : Layer (Fin 27) Nat :=
  ⟨fullCodes f,x.first,x.second⟩

private theorem inside_keys (f : Frag) :
    (layer (fragment f)).alphabet.all (fun z => z<3^(diagram f).free.length)=true := by
  cases f <;> native_decide

private theorem in_range (f : Frag) (z : Nat) (hz : z∈(layer (fragment f)).alphabet) : z∈fullCodes f :=
  List.mem_range.mpr (of_decide_eq_true (List.all_eq_true.mp (inside_keys f) z hz))

private theorem unique_keys (p : Piece) : (layer p).alphabet.Nodup := by
  change ((byBoundary p).toList.map Prod.fst).Nodup
  apply List.pairwise_map.mpr
  exact (Std.HashMap.distinct_keys_toList (m:=byBoundary p)).imp (fun h => by simpa using h)

private theorem outside_key (f : Frag) (z : Nat) (h : z∉(layer (fragment f)).alphabet) (i j : Fin 27) :
    entryJet (fragment f) z i j=zero := by
  have absent : z∉byBoundary (fragment f) := by
    intro mem
    obtain ⟨v,eqn⟩ := Option.isSome_iff_exists.mp (Std.HashMap.mem_iff_isSome_getElem?.mp mem)
    exact h (List.mem_map.mpr ⟨(z,v),Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr eqn,rfl⟩)
  simp [entryJet,Std.HashMap.getD_eq_fallback absent,LocalMoments.read,zero]

theorem all_linear (fs : List Frag) (cups : Bool) (i : Fin 27) :
    linearMass states boundaryState (fs.map fun f=>expand f (weightedLayer f cups)) i=
      linearMass states boundaryState (fs.map fun f=>weightedLayer f cups) i := by
  induction fs generalizing i with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons,linearMass]
    apply sum_eq; intro j _
    rw [ih]
    apply congrArg (fun x => prod x _)
    apply extend_sum _ _ (unique_keys _) List.nodup_range (in_range f)
    intro z _ h
    change unary f cups z i j=zero
    simp only [unary,outside_key f z h]
    cases cups <;> simp [prod,zero]

theorem all_squares (fs : List Frag) (i j : Fin 27) :
    mixed states boundaryState boundaryState (fs.map fun f=>expand f (layer (fragment f))) i j=
      mixed states boundaryState boundaryState (fs.map fun f=>layer (fragment f)) i j := by
  induction fs generalizing i j with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons,mixed]
    apply sum_eq; intro a _; apply sum_eq; intro b _
    rw [ih]
    apply congrArg (fun x => prod x _)
    apply extend_sum _ _ (unique_keys _) List.nodup_range (in_range f)
    intro z _ h
    change prod (entryJet _ z _ _) (entryJet _ z _ _)=_
    rw [outside_key f z h]; simp [prod,zero]

theorem invisible_alphabet (fs : List Frag) (layers : Frag → Layer (Fin 27) Nat) (w : List Nat) (i : Fin 27) (b : Bool) :
    MuThree.StripMoments.coordinate states b boundaryState (fs.map (fun f=>expand f (layers f))) w i=
      MuThree.StripMoments.coordinate states b boundaryState (fs.map layers) w i := by
  induction fs generalizing w i with
  | nil => rfl
  | cons f fs ih =>
    cases w with
    | nil => rfl
    | cons z zs =>
      simp only [List.map_cons,MuThree.StripMoments.coordinate]
      apply sum_eq; intro j _
      rw [ih]
      cases b <;> rfl

def labels : List Frag → List (List Nat)
  | [] => [[]]
  | f::fs => (fullCodes f).flatMap (fun z => (labels fs).map (z::·))

private theorem full_alphabet (fs : List Frag) (layers : Frag → Layer (Fin 27) Nat) :
    words (fs.map (fun f => expand f (layers f)))=labels fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [List.map_cons,words,ih,labels]; rfl

private theorem head_mem (f : Frag) (fs : List Frag) (a : List Nat) :
    a∈labels (f::fs) ↔ ∃ z∈fullCodes f, ∃ t∈labels fs, z::t=a := by
  simp [labels,List.mem_flatMap,List.mem_map]

private theorem tail_shape (k : Nat) (w : List Nat) (h : w∈labels (fragments k)) :
    ∃ us z, us.length=k ∧ (∀v∈us,v<729) ∧ z<59049 ∧ us++[z]=w := by
  induction k generalizing w with
  | zero =>
    change w∈labels [.right] at h
    obtain ⟨z,inRange,t,mem,rfl⟩ := (head_mem ..).mp h
    have this : t=[] := by simpa [labels] using mem
    subst t
    exact ⟨[],z,rfl,by simp,List.mem_range.mp inRange,rfl⟩
  | succ k ih =>
    change w∈labels (.cell::fragments k) at h
    obtain ⟨u,hr,t,mem,rfl⟩ := (head_mem ..).mp h
    obtain ⟨us,z,len,bounds,last,rfl⟩ := ih t mem
    refine ⟨u::us,z,by simp [len],?_,last,rfl⟩
    intro a ha; rcases List.mem_cons.mp ha with rfl|h
    · exact List.mem_range.mp hr
    · exact bounds _ h

def family (k : Nat) := Frag.left::fragments k

theorem full_shape (k : Nat) (w : List Nat) (h : w∈labels (family k)) :
    ∃ u us z, us.length=k ∧ u<6561 ∧ (∀v∈us,v<729) ∧ z<59049 ∧ u::(us++[z])=w := by
  obtain ⟨u,bu,t,mem,rfl⟩:=(head_mem ..).mp h
  obtain ⟨us,z,len,bounds,last,rfl⟩:=tail_shape k t mem
  exact ⟨u,us,z,len,List.mem_range.mp bu,bounds,last,rfl⟩

private theorem layered (k : Nat) : (family k).map (fun f=>layer (fragment f))=chain k := by
  simp [family,fragments,chain,pieces,fragment]

private theorem plain (f : Frag) : weightedLayer f false=layer (fragment f) := rfl

def actualWord : List Nat → WebMu.Word
  | [] => []
  | u::zs => outerWord u zs.dropLast (zs.getLastD 0)

private theorem wordOf (u z : Nat) (us : List Nat) : actualWord (u::(us++[z]))=outerWord u us z := by
  simp [actualWord]

def actualJet (k : Nat) (w : List Nat) : Jet :=
  JetLaurent.atHeight (Circuits.coordinate (signed k) [] (actualWord w)) 0
def actualCup (k : Nat) (w : List Nat) : Jet :=
  JetLaurent.atHeight (Circuits.coordinate (matchSigned k) [] (actualWord w)) 0

variable (R : WebMu.Revised.Bar.BarReferences) (A : WebMu.Revised.Bar.AtomicCoordinates R)

include R A

private theorem actual_entry (k : Nat) (w : List Nat) (h : w∈labels (family k)) (b : Bool) :
    actualJet k w=MuThree.StripMoments.coordinate states b boundaryState (chain k) w 0 ∧
    actualCup k w=cupWord (family k) w := by
  obtain ⟨u,us,z,rfl,hu,hs,hz,rfl⟩ := full_shape k w h
  simp only [actualJet,actualCup,wordOf]
  exact ⟨(signed_closed_word R A u us z hu hs hz b).2,(signed_matching_word R A u us z hu hs hz).2⟩

private theorem all_w (k : Nat) :
    sum (labels (family k)) (actualJet k)=
      sum (words (chain k)) (fun w => MuThree.StripMoments.coordinate states false boundaryState (chain k) w 0) := by
  let fs:=family k
  have point (w : List Nat) (h : w∈labels fs) : actualJet k w=
      MuThree.StripMoments.coordinate states false boundaryState (fs.map fun f=>expand f (weightedLayer f false)) w 0 := by
    rw [invisible_alphabet,show fs.map (fun f=>weightedLayer f false)=chain k by simpa only [plain] using layered k]
    exact (actual_entry R A k w h false).1
  rw [sum_eq _ point,←full_alphabet fs (fun f=>weightedLayer f false),linear_is_word_sum,all_linear,
      show fs.map (fun f=>weightedLayer f false)=chain k by simpa only [plain] using layered k,linear_is_word_sum]

theorem actual_first (k : Nat) :
    let t:=sum (labels (family k)) (actualJet k)
    t.constant=2 ∧ t.linear=169*3^k+9*((k:Int)+2)-2 := by
  dsimp only
  rw [all_w R A]
  exact first_from_words k

private theorem all_ww (k : Nat) :
    sum (labels (family k)) (fun w=>prod (actualJet k w) (actualJet k w))=squaredWordSum k := by
  let fs:=family k
  let layerOf:=fun f : Frag=>layer (fragment f)
  let all:=fs.map fun f=>expand f (layerOf f)
  have entry (w : List Nat) (h : w∈labels fs) (b : Bool) :
      actualJet k w=MuThree.StripMoments.coordinate states b boundaryState all w 0 := by
    change _=MuThree.StripMoments.coordinate _ _ _ (fs.map _) _ _
    rw [invisible_alphabet,(layered k)]
    exact (actual_entry R A _ _ h b).1
  have pt (w : List Nat) (h : w∈labels fs) : prod (actualJet k w) (actualJet k w)=
      prod (MuThree.StripMoments.coordinate states false boundaryState all w 0)
        (MuThree.StripMoments.coordinate states true boundaryState all w 0) :=
    ((congrArg (fun a=>prod a (actualJet k w)) (entry w h false)).trans (congrArg (fun a=>prod _ a) (entry w h true)))
  rw [sum_eq _ pt,←full_alphabet fs layerOf,mixed_is_word_sum]
  change mixed _ _ _ (fs.map _) _ _=_
  rw [all_squares,layered k,squaredWordSum,mixed_is_word_sum]

theorem actual_squares (k : Nat) :
    let s:=sum (labels (family k)) (fun w=>prod (actualJet k w) (actualJet k w))
    s.constant=2 ∧ s.quadratic=169*3^k+19*((k:Int)+2)+2 := by
  dsimp only
  rw [all_ww R A]
  exact all_colored_word_squares k

private theorem all_wr (k : Nat) : sum (labels (family k)) (fun w=>prod (actualJet k w) (actualCup k w))=
    linearMass states boundaryState (weightedLayer .left true::tailWeighted k) 0 := by
  let fs:=family k
  let ws:=fun f : Frag=>weightedLayer f true
  let all:=fs.map fun f=>expand f (ws f)
  have pt (w : List Nat) (h : w∈labels fs) : prod (actualJet k w) (actualCup k w)=
      MuThree.StripMoments.coordinate states false boundaryState all w 0 := by
    have e:=actual_entry R A k w h false
    change _=MuThree.StripMoments.coordinate _ _ _ (fs.map _) _ _
    rw [invisible_alphabet,weight_is_product,layered k,e.1,e.2]
  rw [sum_eq _ pt,←full_alphabet fs ws,linear_is_word_sum]
  change linearMass _ _ (fs.map _) _=_
  rw [all_linear]
  rfl

theorem actual_mixed (k : Nat) :
    let s:=sum (labels (family k)) (fun w=>prod (actualJet k w) (actualCup k w))
    s.constant=1 ∧ s.quadratic=8*((k:Int)+2)+5 := by
  dsimp only
  rw [all_wr R A,weighted_complete]
  exact Matching.all_top_mixed k

omit R A
open WebMu WebMu.Revised WebMu.Revised.Bar

private theorem labels_distinct (fs : List Frag) : (labels fs).Nodup := by
  induction fs with
  | nil => simp [labels]
  | cons f fs ih =>
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      exact List.pairwise_map.mpr (ih.imp (fun h eqn => h (List.cons.inj eqn).2))
    · apply List.nodup_range.imp
      intro a b h x hx y hy eqn
      obtain ⟨xs,_,rfl⟩:=List.mem_map.mp hx
      obtain ⟨ys,_,rfl⟩:=List.mem_map.mp hy
      exact h (List.cons.inj eqn).1

private theorem tail_labels (us : List Nat) (z : Nat) (bounds : ∀u∈us,u<729) (last : z<59049) :
    us++[z]∈labels (fragments us.length) := by
  induction us with
  | nil => exact (head_mem .right [] [z]).mpr ⟨z,List.mem_range.mpr last,[],by simp [labels],rfl⟩
  | cons u us ih =>
    exact (head_mem .cell (fragments us.length) _).mpr ⟨u,List.mem_range.mpr (bounds _ (by simp)),
      _,ih (fun a h=>bounds a (by simp [h])),rfl⟩

private theorem label_valid (k : Nat) (w : List Nat) (h : w∈labels (family k)) :
    validWord (boundary k).length (actualWord w)=true := by
  obtain ⟨u,us,z,rfl,hu,hs,hz,rfl⟩ := full_shape k w h
  have up := (exterior_inverse .left u hu).2
  have halves := Strip.valid_split 5 3 _ up
  have tail := tail_valid us z hs hz
  rw [wordOf]
  simp only [boundary,List.length_append]
  exact validWord_append_local halves.1 (validWord_append_local tail halves.2)

private theorem physical_distinct (k : Nat) : ((labels (family k)).map actualWord).Nodup := by
  apply List.pairwise_map.mpr
  apply (labels_distinct (family k)).imp_of_mem
  intro a b ha hb ne same
  obtain ⟨u,us,z,rfl,hu,hs,hz,rfl⟩:=full_shape k a ha
  obtain ⟨v,vs,t,len,hv,hi,ht,rfl⟩:=full_shape us.length b hb
  have e := congrArg (readOuter us.length) same
  simp only [wordOf] at e
  rw [boundary_restore u us z hu hs hz,←len,boundary_restore v vs t hv hi ht] at e
  exact ne (congrArg (fun x : Nat × List Nat × Nat => x.1::(x.2.1++[x.2.2])) e)

theorem signed_basis (k : Nat) : ((labels (family k)).map actualWord).Perm (completeWords (boundary k).length) := by
  have iff_mem (w : WebMu.Word) : w∈(labels (family k)).map actualWord ↔ w∈completeWords (boundary k).length := by
    rw [completeWords_mem]
    constructor
    · intro h
      obtain ⟨l,hl,rfl⟩:=List.mem_map.mp h
      exact label_valid k l hl
    · intro hw
      have cut:=boundary_chart k w hw
      generalize eqn : readOuter k w=out at cut
      obtain ⟨u,us,z⟩:=out
      obtain ⟨hu,len,hs,hz,restore⟩:=cut
      subst k
      exact List.mem_map.mpr ⟨u::(us++[z]),(head_mem _ _ _).mpr ⟨u,List.mem_range.mpr hu,_,tail_labels us z hs hz,rfl⟩,(wordOf ..).trans restore⟩
  apply List.perm_iff_count.mpr
  intro w
  have l:=List.nodup_iff_count.mp (physical_distinct k) w
  have r:=List.nodup_iff_count.mp (completeWords_nodup (boundary k).length) w
  by_cases h : w∈(labels (family k)).map actualWord
  · have hl:=List.count_pos_iff.mpr h
    have hr:=List.count_pos_iff.mpr ((iff_mem w).mp h)
    omega
  · rw [List.count_eq_zero_of_not_mem h,List.count_eq_zero_of_not_mem (fun hw=>h ((iff_mem w).mpr hw))]

include R A

/-- The complete word sums use every signed tensor coordinate exactly
once, in the actual clockwise output order of the physical spider circuits. -/
theorem physical_moments (k : Nat) :
    let s:=completeWords (boundary k).length
    let w:=fun a => JetLaurent.atHeight (Circuits.coordinate (signed k) [] a) 0
    let r:=fun a => JetLaurent.atHeight (Circuits.coordinate (matchSigned k) [] a) 0
    let linear:=sum s w
    let squares:=sum s (fun a=>prod (w a) (w a))
    let mixed:=sum s (fun a=>prod (w a) (r a))
    linear.constant=2 ∧ linear.linear=169*3^k+9*((k:Int)+2)-2 ∧
    squares.constant=2 ∧ squares.quadratic=169*3^k+19*((k:Int)+2)+2 ∧
    mixed.constant=1 ∧ mixed.quadratic=8*((k:Int)+2)+5 := by
  have changeBasis (f : WebMu.Word→Jet) :
      sum (completeWords (boundary k).length) f=sum (labels (family k)) (fun l=>f (actualWord l)) :=
    (perm_sum f (signed_basis k).symm).trans (sum_map ..)
  dsimp only
  simp only [changeBasis]
  exact ⟨(actual_first R A k).1,(actual_first R A k).2,(actual_squares R A k).1,(actual_squares R A k).2,
    actual_mixed R A k⟩

end MuThree.StripMass.ColoredWords
