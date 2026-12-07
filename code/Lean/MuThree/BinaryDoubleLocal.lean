import MuThree.BinaryDoubleAtlas

/-! Local incidence certificate for the entire mate array, including
reflected pendant ends, and the cyclic order at every interior vertex. -/
namespace MuThree.BinaryGeometry.DoubleLocal
open BinaryRail Cells Disk Web Numbering Incidence MarkedCensus
open Schedule Traversal Pieces FragmentStars FragmentGraphs FoamSites MixedClosure Doubled Matching DigonLaw
open DoubleOwners DoubleWires DoubleEdges DoubleSlots DoubleAtlas
open MuThree.Double.Diagram

def Peer (p : Layout) (a b : Bool×Atom) := ∃d : Flag p, physical p d=a ∧ physical p (partner p d)=b

theorem symmetric {p : Layout} {a b : Bool×Atom} (h : Peer p a b) : Peer p b a := by
  obtain ⟨d,rfl,rfl⟩ := h
  exact ⟨partner p d,rfl,congrArg (physical p) (involution p d)⟩

theorem local_material (p : Layout) (q : Piece) (ok : admissible p q) (s : Bool)
    (a b : FragmentGraphs.End) (h : (a,b)∈material (kind q)) :
    Peer p (label p q (s,a)) (label p q (s,b)) := by
  have v : realize p s (DoubleWires.read p q a,DoubleWires.read p q b) := by
    rcases List.mem_append.mp h with h|h
    · obtain ⟨i,owned,e⟩ := List.mem_map.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact across p s _ (edge_inverse p q ok i owned).1
    · exact local_rows p q ok s _ (List.mem_map.mpr ⟨(a,b),h,rfl⟩)
  obtain ⟨x,y,hx,hy,edge⟩ := v
  refine ⟨(s,x),Prod.ext rfl hx,?_⟩
  rw [edge];exact Prod.ext rfl hy

theorem local_pendant (p : Layout) (q : Piece) (ok : admissible p q) (s b : Bool)
    (i : Nat) (m : i∈marks (kind q)) :
    Peer p (label p q (s,.corner i b .pendant)) (label p q (!s,.corner i b .pendant)) := by
  have hit : (s,FragmentGraphs.End.corner i b .pendant)∈ends (kind q) := by
    cases s <;> cases b <;> simp [ends,live,branches,m]
  obtain ⟨⟨t,d⟩,same,_⟩ := inverse p q ok _ hit rfl
  have hs : t=s := congrArg Prod.fst same
  subst t
  cases d with
  | core d => obtain ⟨x,k⟩ := d; simp [physical,label,atom,DoubleWires.read] at same
  | inserted l k =>
    have h := congrArg Prod.snd same
    change Atom.corner _ _ k=Atom.corner _ _ .pendant at h
    have k' := (Atom.corner.inj h).2.2
    subst k
    have y := congrArg Prod.snd same
    exact ⟨_,same,Prod.ext rfl y⟩

theorem category_law (p : Layout) (q : Piece) (ok : admissible p q) (a b : SEnd)
    (h : category (kind q) a b=true) :
    (if left a || left b then label p q a=label p q b else Peer p (label p q a) (label p q b)) := by
  rcases a with ⟨s,a⟩; rcases b with ⟨t,b⟩
  by_cases same : s=t
  · subst t
    by_cases west : (left (s,a) || left (s,b)) = true
    · rw [if_pos west]
      have w : (a,b)∈westLinks (kind q) ∨ (b,a)∈westLinks (kind q) := by
        simpa only [category,Prod.fst,Prod.snd,ite_true,eq_self,west,decide_eq_true_eq] using h
      rcases w with w|w
      · exact Prod.ext rfl (straight p q _ _ w)
      · exact Prod.ext rfl (straight p q _ _ w).symm
    · rw [if_neg west]
      have rest : ((a,b)∈material (kind q) ∨ (b,a)∈material (kind q)) ∧ (body (s,a) || body (s,b))=true := by
        simpa only [category,Prod.fst,Prod.snd,ite_true,eq_self,if_neg west,Bool.and_eq_true,decide_eq_true_eq] using h
      rcases rest.1 with w|w
      · exact local_material p q ok s _ _ w
      · exact symmetric (local_material p q ok s _ _ w)
  · simp only [category,Prod.fst,Prod.snd,if_neg same] at h
    cases a with
    | port _ _ | hub _ _ _ => contradiction
    | corner i u a =>
      cases a with
      | exterior | middle => contradiction
      | pendant =>
        cases b with
        | port _ _ | hub _ _ _ => contradiction
        | corner j v b =>
          cases b with
          | exterior | middle => contradiction
          | pendant =>
            simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
            obtain ⟨⟨rfl,rfl⟩,m⟩ := h
            have opposite : t=(!s) := by cases s <;> cases t <;> simp_all
            subst t
            exact local_pendant p q ok s u i m

theorem turn_law (p : Layout) (q : Piece) (a : SEnd) :
    label p q (vertexTurn a)=(a.1,atomTurn a.1 (DoubleWires.read p q a.2)) ∨ left a=true ∨ right a=true := by
  obtain ⟨s,a⟩ := a
  cases a with
  | port east row => cases east <;> simp [left,right]
  | hub i b k => left;rfl
  | corner i b k => left;rfl

theorem raw_edge (p : Layout) (q : Piece) (ok : admissible p q) (i : Fin (raw (kind q)).size) :
    let a := atIndex (kind q) i
    let b := atIndex (kind q) (mate (raw (kind q)) i)
    if left a || left b then label p q a=label p q b else Peer p (label p q a) (label p q b) :=
  category_law p q ok _ _ (decoded _ i).2.2.2.1

theorem raw_turn (p : Layout) (q : Piece) (i : Fin (raw (kind q)).size)
    (hi : boundary (kind q)≤i.val) (d : Flag p)
    (h : physical p d=label p q (atIndex (kind q) i)) :
    physical p (turnSheet p d)=label p q (atIndex (kind q) (rot (boundary (kind q)) i)) := by
  let a := atIndex (kind q) i
  have val := decoded (kind q) i
  rw [val.2.2.2.2.1]
  have hb : body a=true := val.2.2.2.2.2.2.2.mpr hi
  have lt := turn_law p q a
  rcases lt with yes|l|r
  · rw [yes]
    have hs : d.1=a.1 := congrArg Prod.fst h
    have hv : atom p d.2=DoubleWires.read p q a.2 := congrArg Prod.snd h
    obtain ⟨s,d⟩ := d
    change s=a.1 at hs
    exact Prod.ext hs (by rw [show (physical p (turnSheet p (s,d))).2=_ from actual_turn p s d,hv,hs])
  · simp [body,l] at hb
  · simp [body,r] at hb

end MuThree.BinaryGeometry.DoubleLocal
