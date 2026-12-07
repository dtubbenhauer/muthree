import MuThree.AffineKostka

namespace MuThree.Affine.PairedChoices

/-- One binary choice for each of the s−2 middle pairs in even row 2s.
The outer constructor at n+1 is the last even row 2(n+3). -/
inductive Selection : Nat → Type where
  | empty : Selection 0
  | row {n : Nat} (bits : Fin (n+1)→Bool) (prev : Selection n) : Selection (n+1)

def choose : {n : Nat} → Selection n → Nat→Nat→Bool
  | _,.empty,_,_ => true
  | n+1,.row bits prev,i,r =>
      if i=2*n+6 then
        if h : (r-3)/2<n+1 then bits ⟨(r-3)/2,h⟩ else true
      else choose prev i r

def bad {t : Nat} (bits : Fin t→Bool) := ∃k, bits k=false

instance {t : Nat} (bits : Fin t→Bool) : Decidable (bad bits) :=
  inferInstanceAs (Decidable (∃k, bits k=false))

theorem bad_iff (bits : Fin (n+1)→Bool) (prev : Selection n) :
    hasDown (choose (.row bits prev)) (2*n+6) ↔ bad bits := by
  constructor
  · rintro ⟨r,hl,hr,ho,e⟩
    have cap : (r-3)/2<n+1 := by omega
    exact ⟨⟨_,cap⟩,by simpa [choose,cap] using e⟩
  · rintro ⟨k,hk⟩
    let r := 2*k.val+3
    have eq : (r-3)/2=k.val := by dsimp [r];omega
    refine ⟨r,by dsimp [r];omega,by dsimp [r];omega,by dsimp [r];omega,?_⟩
    simpa [choose,eq,k.isLt] using hk

def all_choices : (n : Nat) → List (Selection n)
  | 0 => [.empty]
  | n+1 => (bitWords (n+1)).flatMap (fun b=>(all_choices n).map (Selection.row b))

theorem selections_nodup (n : Nat) : (all_choices n).Nodup := by
  induction n with
  | zero => simp [all_choices]
  | succ n ih =>
    have aux (bs : List (Fin (n+1)→Bool)) (nd : bs.Nodup) :
        (bs.flatMap (fun b=>(all_choices n).map (Selection.row b))).Nodup := by
      induction bs with
      | nil => simp
      | cons b bs rec =>
        have hb := List.nodup_cons.mp nd
        apply List.nodup_append.mpr
        refine ⟨List.pairwise_map.mpr (ih.imp (fun ne eq=>ne (Selection.row.inj eq).2)),rec hb.2,?_⟩
        intro x hx y hy eq
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
        obtain ⟨d,hd,h⟩ := List.mem_flatMap.mp hy
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
        exact hb.1 ((Selection.row.inj eq).1 ▸ hd)
    exact aux _ (bitWords_nodup _)

private theorem rows_recover (x y : Selection n)
    (same : ∀ i≤2*n+4, ∀r, i%2=0 → r%2=1 → 1<r → r+1<i → choose x i r=choose y i r) : x=y := by
  induction x with
  | empty => cases y; rfl
  | @row n b x ih =>
    cases y with
    | row c y =>
      have bits : b=c := by
        funext k
        let r := 2*k.val+3
        have eq : (r-3)/2=k.val := by dsimp [r];omega
        have e := same (2*n+6) (by omega) r (by omega) (by dsimp [r];omega) (by dsimp [r];omega) (by dsimp [r];omega)
        simpa [choose,eq,k.isLt] using e
      have sl : x=y := by
        apply ih
        intro i hi r even odd low up
        simpa [choose,show i≠2*n+6 by omega] using same i (by omega) r even odd low up
      rw [bits,sl]

theorem filling_inj (m : Nat) (hm : 2≤m) (x y : Selection (m-2))
    (eq : filling m (paired (choose x))=filling m (paired (choose y))) : x=y := by
  have entries := filling_recovers m hm _ _ eq
  apply rows_recover
  intro i hi r even odd low high
  exact paired_injective_on_free m _ _ even odd low high (fun j hj=>
    congrFun (congrFun entries ⟨i,by omega⟩) ⟨j,by change j<i;omega⟩)

theorem fillings_nodup (m : Nat) (hm : 2≤m) :
    ((all_choices (m-2)).map (fun x=>filling m (paired (choose x)))).Nodup :=
  List.pairwise_map.mpr ((selections_nodup _).imp (fun ne eq=>ne (filling_inj m hm _ _ eq)))

end MuThree.Affine.PairedChoices
