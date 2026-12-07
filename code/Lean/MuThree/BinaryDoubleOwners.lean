import MuThree.BinaryDoubleWires

/-! Assign every trivalent hub of the mirror double to exactly one slab.
Interior hub assignments use the polygon edge, while a subdivision belongs
to its own marked polygon corner. The formulas are inverse to the local
addresses for both caps and for every ear and rung. -/
namespace MuThree.BinaryGeometry.DoubleOwners
open BinaryRail Cells Disk Web Numbering Incidence MarkedCensus
open Schedule Traversal Pieces FragmentStars FragmentGraphs FoamSites MixedClosure

def lastPiece (p : Layout) (j : Nat) := if j+1<p.gaps then Piece.move (.D j) else .right

def ownsEdge (p : Layout) : Name→Piece×Nat
  | .free (.cap side i) => if side then (.right,7+i) else (.left,5+i)
  | .free (.ear j t i) => (.move (.A j t),5+i)
  | .free (.top j t) => if t<p.height j then (.move (.A j t),0) else (lastPiece p j,0)
  | .free (.topEnd j) => (lastPiece p j,4)
  | .free (.bottom j b) => (lastPiece p j,if b then 5 else 1)
  | .chord (.ear j t) => (.move (.A j t),4)
  | .chord (.rung j) => if j=0 then (.left,4) else (lastPiece p (j-1),6)

def ownsCorner (p : Layout) : FreeKey→Piece×Nat
  | .cap false i => (.left,if i=4 then 1 else i+2)
  | .cap true i => (.right,if i=0 then 2 else i+3)
  | .ear j t i => (.move (.A j t),if i=0 then 0 else i+1)
  | .top 0 0 => (.left,0)
  | .top (j+1) 0 => (.move (.D j),2)
  | .top j (t+1) => (.move (.A j t),1)
  | .topEnd j => (lastPiece p j,0)
  | .bottom j b => (lastPiece p j,if b then 3 else 1)

def validName (p : Layout) : Name→Prop | .free k => validFree p k | .chord j => p.validJoin j

private theorem end_or_inner (p : Layout) (j : Nat) (h : j<p.gaps) :
    (lastPiece p j=.move (.D j) ∧ j+1<p.gaps) ∨ (lastPiece p j=.right ∧ j=p.gaps-1) := by
  by_cases b : j+1<p.gaps <;> simp [lastPiece,b] <;> omega

theorem edge_home (p : Layout) (n : Name) (h : validName p n) :
    let (q,k) := ownsEdge p n
    admissible p q ∧ k∈owns (kind q) ∧ rename p q k=n := by
  have g := p.nonempty
  cases n with
  | free f =>
    cases f with
    | cap b i =>
      change i<5 at h
      have a : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
      cases b <;> rcases a with rfl|rfl|rfl|rfl|rfl <;> exact ⟨trivial,by simp [kind,owns,internal],rfl⟩
    | ear j t i =>
      obtain ⟨v,w,k⟩ := h
      have a : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
      rcases a with rfl|rfl|rfl|rfl|rfl <;> exact ⟨⟨v,w⟩,by simp [kind,owns,internal],rfl⟩
    | top j t =>
      obtain ⟨v,bound⟩ := h
      by_cases b : t<p.height j
      · simp [ownsEdge,b,admissible,validTag,v,kind,owns,internal,rename]
      · have e : t=p.height j := by omega
        rcases end_or_inner p j v with ⟨x,lt⟩|⟨x,hj⟩
        · simp [ownsEdge,b,x,admissible,validTag,lt,kind,owns,internal,rename,e]
        · rw [ownsEdge,if_neg b,x]; simp [admissible,kind,owns,internal,rename,e,hj]
    | topEnd j | bottom j b =>
      all_goals change j<p.gaps at h; rcases end_or_inner p j h with ⟨x,lt⟩|⟨x,hj⟩
      all_goals first | cases b | skip
      all_goals simp [ownsEdge,x,admissible,validTag,kind,owns,internal,rename] <;> grind
  | chord j =>
    cases j with
    | ear j t => exact ⟨h,by simp [kind,owns,internal],rfl⟩
    | rung j =>
      change j≤p.gaps at h
      by_cases z : j=0
      · subst j; exact ⟨trivial,by simp [kind,owns,internal],rfl⟩
      · have bound : j-1<p.gaps := by omega
        have back : j-1+1=j := by omega
        rcases end_or_inner p (j-1) bound with ⟨x,lt⟩|⟨x,hj⟩
        · simp [ownsEdge,z,x,admissible,validTag,lt,kind,owns,internal,rename,back] <;> omega
        · have eq : j=p.gaps := by omega
          rw [ownsEdge,if_neg z,x]; exact ⟨trivial,by decide,congrArg (fun j => Name.chord (.rung j)) eq.symm⟩

theorem edge_inverse (p : Layout) (q : Piece) (a : admissible p q) (i : Nat) (h : i∈owns (kind q)) :
    validName p (rename p q i) ∧ ownsEdge p (rename p q i)=(q,i) := by
  have g := p.nonempty
  cases q with
  | left =>
    simp [kind,owns,internal] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [validName,rename,ownsEdge,validFree,Layout.validJoin]
  | right =>
    simp [kind,owns,internal] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [validName,rename,ownsEdge,validFree,Layout.validJoin,lastPiece,show p.gaps≠0 by omega] <;> omega
  | move t =>
    cases t with
    | A j t =>
      obtain ⟨jv,tv⟩ := a
      simp [kind,owns,internal] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [validName,rename,ownsEdge,validFree,Layout.validJoin,jv,tv] <;> omega
    | D j =>
      change j+1<p.gaps at a
      simp [kind,owns,internal] at h
      rcases h with rfl|rfl|rfl|rfl|rfl <;>
        simp [validName,rename,ownsEdge,validFree,Layout.validJoin,lastPiece,a] <;> omega

theorem corner_home (p : Layout) (v : FreeKey) (h : validFree p v) :
    let (q,k) := ownsCorner p v
    admissible p q ∧ (vertices p q)[k]?=some v := by
  have g := p.nonempty
  cases v with
  | cap b i =>
    change i<5 at h
    have a : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    cases b <;> rcases a with rfl|rfl|rfl|rfl|rfl <;> exact ⟨trivial,rfl⟩
  | ear j t i =>
    obtain ⟨v,w,k⟩ := h
    have a : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases a with rfl|rfl|rfl|rfl|rfl <;> exact ⟨⟨v,w⟩,rfl⟩
  | top j t =>
    obtain ⟨v,bound⟩ := h
    cases t with
    | zero =>
      cases j with
      | zero => exact ⟨trivial,rfl⟩
      | succ j => exact ⟨v,rfl⟩
    | succ t => cases j <;> exact ⟨⟨v,bound⟩,rfl⟩
  | topEnd j | bottom j b =>
    all_goals change j<p.gaps at h;rcases end_or_inner p j h with ⟨x,lt⟩|⟨x,hj⟩
    all_goals first | cases b | skip
    all_goals simp [ownsCorner,x,admissible,validTag,vertices,innerKeys,lastKeys,rightKeys] <;> grind

theorem corner_inverse (p : Layout) (q : Piece) (a : admissible p q) (i : Nat) (v : FreeKey)
    (h : (vertices p q)[i]?=some v) : validFree p v ∧ ownsCorner p v=(q,i) := by
  have g := p.nonempty
  have len := (List.getElem?_eq_some_iff.mp h).1
  cases q with
  | left =>
    change i<6 at len
    have is : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
    rcases is with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [vertices,leftKeys] at h <;> subst v <;> simp [validFree,ownsCorner,g]
  | right =>
    change i<8 at len
    have is : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
    rcases is with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [vertices,lastKeys,rightKeys] at h <;> subst v <;> simp [validFree,ownsCorner,lastPiece] <;> omega
  | move t =>
    cases t with
    | A j t =>
      obtain ⟨jv,tv⟩ := a
      change i<6 at len
      have is : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
      rcases is with rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [vertices,innerKeys] at h <;> subst v <;> simp [validFree,ownsCorner,jv,tv] <;> omega
    | D j =>
      change j+1<p.gaps at a
      change i<4 at len
      have is : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
      rcases is with rfl|rfl|rfl|rfl <;>
        simp [vertices,innerKeys] at h <;> subst v <;> simp [validFree,ownsCorner,lastPiece,a] <;> omega

end MuThree.BinaryGeometry.DoubleOwners
