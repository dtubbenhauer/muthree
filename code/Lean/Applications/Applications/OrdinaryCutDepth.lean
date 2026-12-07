import Applications.OrdinaryCutWindow

/-! The shortest dual-face distances and the signed three-column reading
rule of Russell/MPT at a clockwise cut. The height difference is proved
by summing the per-leg one- or two-box updates; it is not an hypothesis. -/
noncomputable section
namespace MuThree.Application.OrdinaryCutDepth
open OrdinaryDualRoutes OrdinaryCutWindow
open Finset

variable {ms:List Bool}
def atIndex (ms:List Bool) (j:ℕ) : Index ms := ⟨j%legs ms,Nat.mod_lt _ (by unfold legs;have:=positive (ms:=ms);omega)⟩
def sectorBefore (B:Cut ms) (j:ℕ) := B.order (atIndex ms (legs ms+j-1))

/-- A face dual presentation, with literal one-edge crossings. Inside the
strip these are crossings of the same geometric material side and the
exposed rod bordering the given boundary sector. A free ray separates its
successive two sectors. All shortest distances are mathlib graph distances. -/
structure Dual (B:Cut ms) where
  Face:Type
  G:SimpleGraph Face
  face:Region ms→Face
  cross {x y} : Cross ms x y → G.Adj (face x) (face y)
  across (j:ℕ) : G.Adj (face (.sector (sectorBefore B j))) (face (.sector (sectorBefore B (j+1))))

def depth {B:Cut ms} (U:Dual B) (j:ℕ) := U.G.dist (U.face (.sector (sectorBefore B 0))) (U.face (.sector (sectorBefore B j)))
def step {B:Cut ms} (U:Dual B) (j:ℕ) : ℤ := (depth U (j+1):ℤ)-depth U j

private theorem walk {B:Cut ms} (U:Dual B) {a b k} (r:Route ms a b k) : ∃w:U.G.Walk (U.face a) (U.face b),w.length=k := by
  induction r with
  | stay=>exact ⟨.nil,rfl⟩
  | step e=>exact ⟨.cons (U.cross e) .nil,rfl⟩
  | append _ _ l r=>
    obtain ⟨p,pv⟩:=l;obtain ⟨q,qv⟩:=r
    exact ⟨p.append q,by rw [SimpleGraph.Walk.length_append,pv,qv]⟩

theorem bounded {B:Cut ms} (U:Dual B) (j:ℕ) : depth U j≤2*(ms.length+2) := by
  obtain ⟨k,bd,route⟩:=sectors ms (sectorBefore B 0) (sectorBefore B j)
  obtain ⟨w,len⟩:=walk U route
  exact (U.G.dist_le w).trans (len ▸ bd)

private theorem reachable_at {B:Cut ms} (U:Dual B) (j:ℕ) :
    U.G.Reachable (U.face (.sector (sectorBefore B 0))) (U.face (.sector (sectorBefore B j))) := by
  obtain ⟨_,_,r⟩:=sectors ms (sectorBefore B 0) (sectorBefore B j)
  obtain ⟨w,_⟩:=walk U r;exact ⟨w⟩

theorem change_one {B:Cut ms} (U:Dual B) (j:ℕ) : -1≤step U j ∧ step U j≤1 := by
  obtain ⟨u,hu⟩:=(reachable_at U j).exists_walk_length_eq_dist
  obtain ⟨v,hv⟩:=(reachable_at U (j+1)).exists_walk_length_eq_dist
  have lo:=U.G.dist_le (v.append ((U.across j).symm.toWalk))
  have hi:=U.G.dist_le (u.append ((U.across j).toWalk))
  simp only [SimpleGraph.Walk.length_append,hu,hv] at lo hi
  change depth U j≤depth U (j+1)+1 at lo
  change depth U (j+1)≤depth U j+1 at hi
  unfold step;omega

/-- Column labels are zero-based here, so their mathematical labels
are c+1. A negative leg omits exactly the column 2+δ. -/
def box (neg:Bool) (delta:ℤ) (c:Fin 3) : ℕ :=
  if neg then (if (c.val:ℤ)+1=2+delta then 0 else 1)
  else (if (c.val:ℤ)+1=2-delta then 1 else 0)

theorem single_box (neg:Bool) (delta:ℤ) (lo: -1≤delta) (hi:delta≤1) :
    ((box neg delta 0:ℤ)-box neg delta 2=delta) ∧
    box neg delta 0+box neg delta 1+box neg delta 2=(if neg then 2 else 1) := by
  interval_cases delta <;> cases neg <;> decide

def boxAt {B:Cut ms} (U:Dual B) (rev:Bool) (j:ℕ) (col:Fin 3) := box (neg B rev (atIndex ms j)) (step U j) col

def height {B:Cut ms} (U:Dual B) (rev:Bool) (j:ℕ) (col:Fin 3) := ∑a∈Finset.range j,boxAt U rev a col

theorem height_depth {B:Cut ms} (U:Dual B) (rev:Bool) (j:ℕ) :
    (height U rev j 0:ℤ)-height U rev j 2=depth U j := by
  induction j with
  | zero=>simp [height,depth,SimpleGraph.dist_self]
  | succ j ih=>
    have k:=single_box (neg B rev (atIndex ms j)) (step U j) (change_one U j).1 (change_one U j).2
    have e:(boxAt U rev j 0:ℤ)-boxAt U rev j 2=(depth U (j+1):ℤ)-depth U j:=k.1
    simp only [height,Finset.sum_range_succ] at ih ⊢;omega

theorem box_content {B:Cut ms} (U:Dual B) (rev:Bool) (r:ℕ) :
    height U rev r 0+height U rev r 1+height U rev r 2=∑a∈Finset.range r,weight B rev (atIndex ms a) := by
  induction r with
  | zero=>simp [height]
  | succ r ih=>
    have e:boxAt U rev r 0+boxAt U rev r 1+boxAt U rev r 2=weight B rev (atIndex ms r):=
      (single_box _ _ (change_one U r).1 (change_one U r).2).2
    simp only [height,Finset.sum_range_succ] at ih ⊢;omega

theorem content_at_half {B:Cut ms} (U:Dual B) (rev:Bool) :
    height U rev (arcs ms) 0+height U rev (arcs ms) 1+height U rev (arcs ms) 2=arcs ms+(twos B rev).card := by
  rw [box_content,←sum_weights]
  let k:Fin (arcs ms) ↪ Index ms:=Fin.castLEEmb (by unfold legs;omega)
  have inc:Finset.univ.map k=initial ms:=by
    ext j;simp only [Finset.mem_map,Finset.mem_univ,true_and,initial,Finset.mem_filter]
    constructor
    · rintro ⟨i,rfl⟩;exact i.isLt
    · intro ok;exact ⟨⟨j.val,ok⟩,Fin.ext rfl⟩
  rw [←inc,Finset.sum_map,←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl;intro i _
  apply congrArg (weight B rev);apply Fin.ext
  exact Nat.mod_eq_of_lt ((k i).isLt)

end MuThree.Application.OrdinaryCutDepth
