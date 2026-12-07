import MuThree.BinaryDoubleSeams
import MuThree.RibbonSlicing

/-! Globally glue every letter and cap, using every dart and every seam
of the actual doubled web. -/
namespace MuThree.BinaryGeometry.DoubleCut
open BinaryRail Cells Schedule Traversal FragmentStars FragmentGraphs DoubleWires DoubleSlots DoubleAtlas
open DoubleSeams DoubleLocal Doubled MuThree.RibbonSlicing MuThree.Double.Diagram

def slab (p : Layout) (q : Piece) : Slab (Bool×Atom) :=
  ⟨west (kind q),east (kind q),raw (kind q),fun i=>label p q (atIndex (kind q) i)⟩

def slabs (w : List Move) := (pieces w).map (slab (ofWord w))

set_option maxRecDepth 6000 in
theorem local_numeric (q : Kind) :
    west q+east q≤(raw q).size ∧
    (∀ i : Fin (raw q).size, mate (raw q) (mate (raw q) i)=i.val ∧
      ((left (atIndex q i) || left (atIndex q (mate (raw q) i)))=true ↔ i.val<west q ∨ mate (raw q) i<west q)) ∧
    (∀ i : Fin (west q), west q≤mate (raw q) i) ∧
    (∀ i : Fin (east q), let j := mate (raw q) (west q+i); j<west q ∨ west q+east q≤j) := by cases q <;> native_decide

theorem slab_local (p : Layout) (q : Piece) (ok : admissible p q) : Local (slab p q) (Peer p) where
  bounds := (local_numeric _).1
  mate_lt i := (decoded _ i).2.2.1
  invol i := ((local_numeric _).2.1 i).1
  west i h := (local_numeric _).2.2.1 ⟨i,h⟩
  east i h := (local_numeric _).2.2.2 ⟨i,h⟩
  bond i := by
    have v := raw_edge p q ok i
    simpa only [((local_numeric _).2.1 i).2] using v

private theorem seam_suffix (p : Layout) (s : Piece) (notLast : s≠.right) (ts : List Tag)
    (agree : stepsAgree p s (ts.map Piece.move++[.right])) :
    suffixSeams (slab p s) ((ts.map Piece.move++[Piece.right]).map (slab p)) := by
  have previous : east (kind s)=8 := by cases s with | left => rfl | move t => cases t <;> rfl | right => contradiction
  induction ts generalizing s with
  | nil =>
    change seam (slab p s) (slab p .right) ∧ _
    exact ⟨⟨previous,fun i hi=>matching_ports p s .right agree.1 i hi (show i<8 by rw [←previous]; exact hi)⟩,rfl⟩
  | cons t ts ih =>
    have next : west (kind (.move t))=8 := by cases t <;> rfl
    have next' : east (kind (.move t))=8 := by cases t <;> rfl
    have matchWidth := previous.trans next.symm
    exact ⟨⟨matchWidth,fun i hi=>matching_ports p s (.move t) agree.1 i hi (matchWidth ▸ hi)⟩,
      ih _ (by simp) agree.2 next'⟩

private theorem positional {f : α→β} {xs : List α} {pre post : List β} {s : β}
    (h : xs.map f=pre++s::post) : ∃ a x b, xs=a++x::b ∧ f x=s ∧ a.length=pre.length := by
  obtain ⟨a,c,hc,ra,rc⟩ := List.map_eq_append_iff.mp h
  obtain ⟨x,b,rfl,rx,_⟩ := List.map_eq_cons_iff.mp rc
  exact ⟨a,x,b,hc,rx,by rw [←ra,List.length_map]⟩

private theorem position (w : List Move) (a : List Piece) (q : Piece) (b : List Piece)
    (h : pieces w=a++q::b) : (pieces w).idxOf q=a.length := by
  have nd := distinct_pieces w
  rw [h] at nd ⊢
  have nm : q∉a := fun hit=>(List.nodup_append.mp nd).2.2 q hit q (by simp) rfl
  simp [List.idxOf_append,nm]

private theorem exposed (p : Layout) (q : Piece) (ok : admissible p q) (i : Nat)
    (b : (slab p q).bound≤i) (sz : i<(slab p q).graph.size) :
    ∃ d, physical p d=(slab p q).name i ∧ addressOf p d=(q,atIndex (kind q) i) := by
  have h := decoded (kind q) ⟨i,sz⟩
  have b' : boundary (kind q)≤i := (ports_fixed (kind q)).2.2 ▸ b
  exact inverse p q ok _ h.1 (h.2.2.2.2.2.2.2.mpr b')

/-- Every length, including the empty word, is one literal cutting of
the reflected material web represented by `Doubled.partner/turnSheet`. -/
theorem physical_cut (w : List Move) : let p:=ofWord w
    Cut (partner p) (turnSheet p) (physical p) (slabs w) where
  injective := physical_injective _
  interior d := by
    let p:=ofWord w
    rcases home : addressOf p d with ⟨q,a⟩
    have H:=homes p d
    rw [home] at H
    have en:=from_names (kind q) H.2.1
    obtain ⟨pre,post,split⟩:=List.mem_iff_append.mp ((mem_pieces w q).mpr H.1)
    refine ⟨pre.map (slab p),slab p q,post.map (slab p),toIndex (kind q) a,by simp [slabs,p,split],?_,en.1,?_⟩
    · have atSlot:=decoded (kind q) ⟨_,en.1⟩
      change west (kind q)+east (kind q)≤_
      rw [(ports_fixed _).2.2]
      apply atSlot.2.2.2.2.2.2.2.mp
      change body (atIndex (kind q) (toIndex (kind q) a))=true
      rw [en.2]; exact H.2.2.1
    · change label p q (atIndex _ _)=physical p d
      rw [en.2]; exact H.2.2.2
  unique pre s post i pre' t post' j h h' bi zi bj zj same := by
    obtain ⟨a,q,b,H,rfl,La⟩:=positional h
    obtain ⟨c,r,e,J,rfl,Lc⟩:=positional h'
    have okq:=(mem_pieces w q).mp (List.mem_iff_append.mpr ⟨a,b,H⟩)
    have okr:=(mem_pieces w r).mp (List.mem_iff_append.mpr ⟨c,e,J⟩)
    obtain ⟨d,D,ad⟩:=exposed _ q okq i bi zi
    obtain ⟨f,F,af⟩:=exposed _ r okr j bj zj
    have eq:=physical_injective _ (D.trans (same.trans F.symm))
    subst f
    obtain ⟨rfl,n⟩:=Prod.mk.inj (ad.symm.trans af)
    have num:=congrArg (toIndex (kind q)) n
    rw [(decoded _ ⟨i,zi⟩).2.1,(decoded _ ⟨j,zj⟩).2.1] at num
    exact ⟨La.symm.trans ((position w a q b H).symm.trans ((position w c q e J).trans Lc)),num⟩
  onto s hs i b sz := by
    obtain ⟨q,hit,rfl⟩:=List.mem_map.mp hs
    obtain ⟨d,D,_⟩:=exposed _ q ((mem_pieces w q).mp hit) i b sz
    exact ⟨d,D⟩
  localLaw s hs := by
    obtain ⟨q,hit,rfl⟩:=List.mem_map.mp hs
    exact slab_local _ q ((mem_pieces w q).mp hit)
  rotation s hs i b sz d eq := by
    obtain ⟨q,hit,rfl⟩:=List.mem_map.mp hs
    change physical _ (turnSheet _ d)=label _ q (atIndex _ (rot (west _+east _) i))
    rw [(ports_fixed _).2.2]
    exact raw_turn _ q ⟨i,sz⟩ ((ports_fixed _).2.2 ▸ b) d eq
  seams := ⟨rfl,seam_suffix _ _ (by decide) _ (sewn_schedule w)⟩

end MuThree.BinaryGeometry.DoubleCut
