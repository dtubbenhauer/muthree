import MuThree.BinaryGeometryIncidence

/-! ## Local stars read from the sewn dissection, with port signs

An exposed side stands for the corner at its tail. The proof checks the
two ends and four intermediate vertices of every cap and ear, both ends
of each rung, and the last upper and lower bivalent sites of each gap.
Its equations also apply to empty runs and adjacent doublings.
-/
namespace MuThree.BinaryGeometry.Incidence

open MuThree.BinaryGeometry.Cells MuThree.BinaryGeometry.Numbering

private theorem free_prev (p : Layout) (k j : FreeKey)
    (h : prevAt p (freeLocation p k)=freeLocation p j) (hj : validFree p j) :
    sidesAt p k = [(.free k,reversedFree k),(.free j,!reversedFree j)] := by
  simp only [sidesAt,h,owner_free p j hj,free_address p j hj,invert]

private theorem chord_prev (p : Layout) (k : FreeKey) (j : Join) (bank : Bool) (l : FreeKey)
    (h : prevAt p (freeLocation p k)=locate p j bank)
    (next : prevAt p (locate p j (!bank))=freeLocation p l)
    (hj : p.validJoin j) (hl : validFree p l) :
    sidesAt p k = [(.free k,reversedFree k),(.chord j,!bank),(.free l,!reversedFree l)] := by
  simp only [sidesAt,h,owner_locate p j hj bank,next,free_address p l hl,invert]

/-- true in the second entry means reverse the globally numbered arrow to
read an outgoing incidence at this corner. -/
def railStar (p : Layout) : FreeKey → List Signed
  | .cap false k =>
    if k=4 then [(.free (.cap false 4),true),(.chord (.rung 0),true),(.free (.bottom 0 false),false)]
    else [(.free (.cap false k),true),(.free (.cap false (k+1)),false)]
  | .cap true 0 => [(.free (.cap true 0),false),(.chord (.rung p.gaps),false),(.free (.topEnd (p.gaps-1)),true)]
  | .cap true (k+1) => [(.free (.cap true (k+1)),false),(.free (.cap true k),true)]
  | .ear j a 0 => [(.free (.ear j a 0),false),(.chord (.ear j a),false),(.free (.top j a),true)]
  | .ear j a (k+1) => [(.free (.ear j a (k+1)),false),(.free (.ear j a k),true)]
  | .top j 0 => [(.free (.top j 0),false),(.chord (.rung j),false),
      (if j=0 then (.free (.cap false 0),false) else (.free (.topEnd (j-1)),true))]
  | .top j (k+1) => [(.free (.top j (k+1)),false),(.chord (.ear j k),true),(.free (.ear j k 4),true)]
  | .topEnd j => [(.free (.topEnd j),false),(.free (.top j (p.height j)),true)]
  | .bottom j false => [(.free (.bottom j false),true),(.free (.bottom j true),false)]
  | .bottom j true => [(.free (.bottom j true),true),(.chord (.rung (j+1)),true),
      (if j+1=p.gaps then (.free (.cap true 4),true) else (.free (.bottom (j+1) false),false))]

theorem geometry_stars (p : Layout) (k : FreeKey) (valid : validFree p k) :
    sidesAt p k = railStar p k := by
  have positive := p.nonempty
  cases k with
  | cap right t =>
    change t<5 at valid
    cases right with
    | false =>
      by_cases h : t=4
      · subst t
        apply chord_prev p _ (.rung 0) false (.bottom 0 false)
        · rfl
        · simp [prevAt,locate,freeLocation,retreat,Layout.size,show 0≠p.gaps by omega]
        · exact Nat.zero_le _
        · exact positive
      · rw [railStar,if_neg h]
        apply free_prev
        · simp [prevAt,freeLocation,retreat,show 0<5-t by omega]; omega
        · change t+1<5; omega
    | true =>
      cases t with
      | zero =>
        apply chord_prev p _ (.rung p.gaps) true (.topEnd (p.gaps-1))
        · simp [prevAt,freeLocation,locate,retreat]
        · simp [prevAt,freeLocation,locate,retreat,show p.gaps≠0 by omega]
        · exact Nat.le_refl _
        · change p.gaps-1<p.gaps; omega
      | succ t =>
        apply free_prev
        · simp [prevAt,freeLocation,retreat]
        · change t<5; omega
  | ear j a t =>
    obtain ⟨hj,ha,ht⟩ := valid
    cases t with
    | zero =>
      apply chord_prev p _ (.ear j a) true (.top j a)
      · simp [prevAt,freeLocation,locate,retreat]
      · simp [prevAt,freeLocation,locate,retreat]
      · exact ⟨hj,ha⟩
      · exact ⟨hj,by omega⟩
    | succ t =>
      apply free_prev
      · simp [prevAt,freeLocation,retreat]
      · exact ⟨hj,ha,by omega⟩
  | top j t =>
    obtain ⟨hj,ht⟩ := valid
    cases t with
    | zero =>
      by_cases start : j=0
      · subst j
        apply chord_prev p _ (.rung 0) true (.cap false 0)
        · simp [prevAt,freeLocation,locate,retreat,show 0≠p.gaps by omega]
        · rfl
        · exact Nat.zero_le _
        · simp [validFree]
      · simp only [railStar,if_neg start]
        apply chord_prev p _ (.rung j) true (.topEnd (j-1))
        · simp [prevAt,freeLocation,locate,retreat,show j≠p.gaps by omega]
        · simp [prevAt,freeLocation,locate,retreat,start]
        · exact Nat.le_of_lt hj
        · change j-1<p.gaps; omega
    | succ t =>
      apply chord_prev p _ (.ear j t) false (.ear j t 4)
      · simp [prevAt,freeLocation,locate,retreat]; omega
      · rfl
      · exact ⟨hj,by omega⟩
      · exact ⟨hj,by omega,by decide⟩
  | topEnd j =>
    apply free_prev p _ (.top j (p.height j))
    · simp [prevAt,freeLocation,retreat]
    · exact ⟨valid,Nat.le_refl _⟩
  | bottom j right =>
    change j<p.gaps at valid
    cases right with
    | false =>
      apply free_prev p _ (.bottom j true)
      · simp [prevAt,freeLocation,retreat]
      · exact valid
    | true =>
      by_cases last : j+1=p.gaps
      · simp only [railStar,if_pos last]
        apply chord_prev p _ (.rung (j+1)) false (.cap true 4)
        · simp [prevAt,locate,freeLocation,retreat]
        · simp [prevAt,locate,freeLocation,retreat,last,Layout.size]
        · change j+1≤p.gaps; omega
        · simp [validFree]
      · simp only [railStar,if_neg last]
        apply chord_prev p _ (.rung (j+1)) false (.bottom (j+1) false)
        · simp [prevAt,locate,freeLocation,retreat]
        · simp [prevAt,locate,freeLocation,retreat,last,Layout.size]
        · change j+1≤p.gaps; omega
        · change j+1<p.gaps; omega

end MuThree.BinaryGeometry.Incidence
