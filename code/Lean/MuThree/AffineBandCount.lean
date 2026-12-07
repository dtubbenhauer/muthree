import MuThree.AffineBandFill

namespace MuThree.Affine.Band

private theorem recover (hm : 2≤m) (hh : 1≤h) (xs ys : List (Ordering m)) (u v : Ordering (m-1))
    (hx : xs∈middleOrders m (h-1)) (hy : ys∈middleOrders m (h-1))
    (eq : label (h:=h) hm xs u=label hm ys v) : xs=ys ∧ u=v := by
  have lx := (middle_data hx).1
  have ly := (middle_data hy).1
  constructor
  · apply List.ext_getElem (lx.trans ly.symm)
    intro j jx jy
    funext r
    let s : Fin h := ⟨if r.val=0 then j+1 else j,by split <;> omega⟩
    let x : Box m h := (r,s)
    have t : layer x=j+1 := by dsimp [x,s,layer];split <;> omega
    have e := congrFun eq x
    simp only [label,t,show j+1≠0 by omega,if_false,Nat.add_right_inj,pos,show j+1≠h by omega,
      Nat.add_sub_cancel,mid,List.getElem?_eq_getElem jx,List.getElem?_eq_getElem jy,Option.getD_some] at e
    exact Fin.ext e
  · funext r
    let x : Box m h := (⟨r.val+1,by omega⟩,⟨h-1,by omega⟩)
    have d : layer x=h := by simp [x,layer,Nat.sub_add_cancel hh]
    have e := congrFun eq x
    simp [label,d,show h≠0 by omega,pos,x] at e
    exact Fin.ext e

def codes (m h : Nat) := (middleOrders m (h-1)).flatMap fun xs=>(orders (m-1)).map (Prod.mk xs)

private theorem code_data {c : List (Ordering m) × Ordering (m-1)} (hc : c∈codes m h) :
    c.1∈middleOrders m (h-1) ∧ c.2∈orders (m-1) := by
  obtain ⟨xs,hx,rest⟩ := List.mem_flatMap.mp hc
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp rest
  exact ⟨hx,hu⟩

def family (m h : Nat) (hm : 2≤m) := (codes m h).map fun c=>label (h:=h) hm c.1 c.2

/-- Line 2793: a concrete family of (m!)^h/m different standard tableaux
of the actual skew diagram (γ+(h^m))/γ. There are h−1 independent orders on m rows, and a final
independent order on m−1 rows. -/
theorem band_count (m h : Nat) (hm : 2≤m) (hh : 1≤h) :
    m*(family m h hm).length=(Windows.factorial m)^h ∧ (family m h hm).Nodup ∧
    ∀T∈family m h hm, Standard m h T := by
  refine ⟨?_,?_,?_⟩
  · simp only [family,List.length_map,codes]
    rw [flat_uniform _ _ (Windows.factorial (m-1)) (by intro x _;simp [orders_length]),middle_size]
    have fac : m*Windows.factorial (m-1)=Windows.factorial m := by
      change _=(Windows.factorial m)
      cases m with
      | zero => omega
      | succ m => rfl
    have eq : m*(Windows.factorial m^(h-1)*Windows.factorial (m-1)) =
        Windows.factorial m^(h-1)*(m*Windows.factorial (m-1)) := by grind
    rw [eq,fac,←Nat.pow_succ];congr 1;omega
  · have nc : (codes m h).Nodup := flat_unique _ _ _ (middle_nodup m _) (orders_nodup _) (fun eq=>Prod.mk.inj eq)
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nc
    intro x y hx hy ne same
    have h := recover hm hh x.1 y.1 x.2 y.2 (code_data hx).1 (code_data hy).1 same
    exact ne (Prod.ext h.1 h.2)
  · intro T mem
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    obtain ⟨first,last⟩ := code_data hx
    exact band_standard hm hh x.1 x.2 first last

end MuThree.Affine.Band
