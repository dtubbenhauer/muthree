import MuThree.OrdinaryPrimeBound
import Mathlib.Tactic
/-! Remark 3B.4. An exactly fitted component of selected hexagons has
one edge outside a spanning tree. Either choice of tail for that edge
extends uniquely by pointing the tree towards that tail. -/
namespace MuThree.Application.HexagonComponents
open MuThree.OrdinaryPlanar

/-- Orient every tree edge towards t. Deleting the last vertex changes
the root to its parent if the deleted vertex was itself the root. -/
def towards (p : ℕ→ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,_,_=>false
  | n+1,t,i=>if i=n then decide (t≠n+1) else towards p n (if t=n+1 then p n else t) i

private theorem tree_congr (p : ℕ→ℕ) (a b : ℕ→Bool) (n : ℕ) (h : ∀i<n,a i=b i) :
    treeSources p a n=treeSources p b n := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [treeSources,h n (by omega),ih (fun i hi=>h i (by omega))]

theorem towards_count (p : ℕ→ℕ) (e : ∀i,p i ≤ i) (n t : ℕ) (ht : t≤n) (v : ℕ) :
    (treeSources p (towards p n t) n).count v=if v≤n ∧ v≠t then 1 else 0 := by
  induction n generalizing t with
  | zero=>simp [treeSources,show t=0 by omega]
  | succ n ih=>
    let dest:=if t=n+1 then p n else t
    have hdest : dest≤n:=by dsimp [dest];split <;> first | exact e _ | omega
    have tail:=tree_congr p (towards p (n+1) t) (towards p n dest) n (fun i hi=>by
      simp [towards,dest,show i≠n by omega])
    rw [treeSources,tail, List.count_cons,ih dest hdest]
    have ep:=e n
    by_cases atLeaf : t=n+1
    · simp only [dest,atLeaf,ite_true,towards,if_pos,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false,beq_iff_eq]
      split_ifs <;> omega
    · simp only [dest,atLeaf,ite_false,towards,if_pos,ne_eq,not_false_eq_true,decide_true,ite_true,beq_iff_eq]
      split_ifs <;> omega

variable {W : Web} (G : Component W)

private theorem oneChord (h : ∀v,perimeter G v=3) {ch tr} (a : Fitting G ch tr) : G.q=1 := by
  rw [outside_tree G a,kappa]
  simp [h]

theorem extend (h : ∀v,perimeter G v=3) (one : G.q=1) (c : Signs G.q) :
    ∃!s : Signs G.n,Fitting G c s := by
  let u : Fin G.q:=⟨0,by omega⟩
  let t:=if c u then (G.chord u).1 else (G.chord u).2
  let dir:=towards (parents G) G.n t.val
  let s : Signs G.n:=fun i=>dir i.val
  have earlier (i : ℕ) : parents G i ≤ i := by unfold parents;split; exact G.earlier _;omega
  have tree:=tree_congr (parents G) (extended s) dir G.n (fun j hj=>by simp [s,extended,hj])
  have listing : List.finRange G.q=[u] := by
    apply List.ext_getElem
    · simp [one]
    · intro j h₁ h₂
      haveI : Subsingleton (Fin G.q):=⟨fun x y=>Fin.ext (by have hx:=x.isLt;have hy:=y.isLt;omega)⟩
      exact Subsingleton.elim _ _
  have fits : Fitting G c s := by
    intro v
    rw [h,sources,listing,tree]
    change (treeSources (parents G) dir G.n ++ [t.val]).count v.val=1
    rw [List.count_append,show (treeSources (parents G) dir G.n).count v.val=_ from
      towards_count _ earlier _ _ (by have:=t.isLt;omega) _]
    have hv:=v.isLt
    by_cases eq:t.val=v.val <;> simp [eq,Ne.symm,show v.val≤G.n by omega] <;> omega
  exact ⟨s,fits,fun z b=>fitting_unique G c z s b fits⟩

theorem component (hex : ∀v,perimeter G v=3) {ch tr} (a : Fitting G ch tr) : count G=2 := by
  classical
  have one:=oneChord G hex a
  have row (c : Signs G.q) : ((MuThree.Affine.bitWords G.n).filter (fun tr=>Fitting G c tr)).length=1 := by
    obtain ⟨s,hs,unique⟩:=extend G hex one c
    let xs:=(MuThree.Affine.bitWords G.n).filter (fun tr=>Fitting G c tr)
    have inS : s∈xs := List.mem_filter.mpr ⟨words_complete _,by simpa using hs⟩
    have only : xs.Perm [s] := (List.perm_ext_iff_of_nodup ((MuThree.Affine.bitWords_nodup _).filter _) (by simp)).mpr
      (fun z=>⟨fun hz=>by simpa using unique z (of_decide_eq_true (List.mem_filter.mp hz).2),
        fun hz=>by obtain rfl:=List.mem_singleton.mp hz;exact inS⟩)
    exact only.length_eq
  simp [count,row,MuThree.Affine.bitWords_length,one]

theorem all_components (gs : List (Component W)) (hex : ∀g∈gs,∀v,perimeter g v=3)
    (adm : ∀g∈gs,∃o : Arrows g,Fitting g o.1 o.2) :
    (simultaneous W gs).length=2^gs.length := by
  rw [product_count]
  induction gs with
  | nil=>rfl
  | cons g gs ih=>
    obtain ⟨o,fit⟩:=adm g (by simp)
    simp only [List.map_cons,integerProduct,List.length_cons]
    rw [component g (hex g (by simp)) fit,ih (fun i hi=>hex i (by simp [hi])) (fun i hi=>adm i (by simp [hi])),pow_succ,Nat.mul_comm]

end MuThree.Application.HexagonComponents
