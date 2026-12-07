import MuThree.AffineKostantSums

namespace MuThree.Affine.Kostant

def raw (F : Formulas m W kostka) (p : Windows.Perm (2*m+1)) :=
  F.P.parts (offset m p (fun _=>0))

private theorem mass (F : Formulas m W K) (H : Nat) (bound : ∀p∈F.weyl, ∀x∈raw F p,degree m x≤H)
    (f : Nat→Int) : total (List.range (H+1)) (fun j=>f j*(K j:Int)) =
      total F.weyl (fun p=>sign m p*total (raw F p) (fun x=>f (degree m x))) := by
  have expand (j : Nat) : f j*(K j:Int) = total F.weyl
      (fun p=>sign m p*(f j*((raw F p).countP (fun x=>degree m x=j):Int))) := by
    rw [F.graded,←total_mul]
    exact total_congr _ (fun p _=>Int.mul_left_comm _ _ _)
  rw [total_congr _ (fun j _=>expand j),total_swap]
  apply total_congr
  intro p hp
  rw [total_mul,hist_moment _ _ _ (bound p hp)]

private theorem strip (F : Formulas m W K) (H : Nat) (bound : ∀p∈F.weyl, ∀x∈raw F p,degree m x≤H)
    (k : index m) :
    total (List.range H) (fun r=>(W.mult (Mean.rootWeight (2*m+1) (Mean.pairs (2*m+1))[k.val] (r+1)):Int))
      = total F.weyl (fun p=>sign m p*total (raw F p) (fun x=>(x k:Int))) := by
  rw [total_congr _ (fun r _=>shifted_mult m W K F k (r+1)),total_swap]
  apply total_congr
  intro p hp
  rw [total_mul,tail_moment]
  apply congrArg
  apply total_congr
  intro x hx
  have hi := Nat.le_trans (coordinate_le_degree m x k) (bound p hp x hx)
  exact Int.min_eq_right (by omega)

private theorem normRoots (F : Formulas m W K) (H : Nat) (bound : ∀p∈F.weyl, ∀x∈raw F p,degree m x≤H) :
    total (List.finRange (Mean.pairs (2*m+1)).length) (fun k=>
      total (List.range H) (fun r=>(W.mult (Mean.rootWeight (2*m+1) (Mean.pairs (2*m+1))[k.val] (r+1)):Int))) =
    total (List.range (H+1)) (fun j=>(j:Int)*(K j:Int)) := by
  rw [mass F H bound,total_congr _ (fun k _=>strip F H bound k),total_swap]
  apply total_congr
  intro p _
  rw [total_mul,total_swap]
  apply congrArg
  exact total_congr _ (fun x _=>total_nat _ x)

private theorem strings_exact (W : Mean.CharacterData m) (S : Mean.RootStrings m W) (H : Nat)
    (large : ∀ k∈Mean.allStrings S,k≤H) :
    total (List.finRange (Mean.pairs (2*m+1)).length) (fun k=>
      total (List.range H) (fun r=>(W.mult (Mean.rootWeight (2*m+1) (Mean.pairs (2*m+1))[k.val] (r+1)):Int))) =
      (Mean.sumNat (Mean.allStrings S) id:Int) := by
  let ps := Mean.pairs (2*m+1)
  have forRoot (p : Nat×Nat) (hp : p∈ps) :
      total (List.range H) (fun r=>(W.mult (Mean.rootWeight (2*m+1) p (r+1)):Int)) =
        total (S.halfLengths p) (fun j=>(j:Int)) := by
    rw [total_congr _ (fun r _=>congrArg (fun n : Nat=>(n:Int)) (S.multiplicity p hp (r+1)))]
    have eq := tail_moment (S.halfLengths p) id H
    simp only [id_eq] at eq
    rw [eq]
    apply total_congr
    intro k hk
    have := large k (List.mem_flatMap.mpr ⟨p,hp,hk⟩)
    exact Int.min_eq_right (by omega)
  have h := total_congr (List.finRange ps.length) (fun k _=>forRoot ps[k.val] (List.getElem_mem _))
  rw [←total_map (List.finRange ps.length) (fun k=>ps[k.val]) (fun p=>total (S.halfLengths p) (fun j=>(j:Int))),
    fin_fetch,←total_flat] at h
  exact h.trans (total_nat _ id)

def charges (K : Nat→Nat) (H : Nat) := (List.range (H+1)).flatMap (fun j=>List.replicate (K j) j)

private theorem charges_sum (K : Nat→Nat) (H : Nat) (f : Nat→Int) :
    total (charges K H) f=total (List.range (H+1)) (fun j=>f j*(K j:Int)) := by
  rw [charges,total_flat]
  exact total_congr _ (fun j _=>total_replicate _ _ _)

private theorem charges_count (K : Nat→Nat) (H j : Nat) : (charges K H).count j=if j≤H then K j else 0 := by
  let f := fun d : Nat=>if j=d then (1:Int) else 0
  have e := charges_sum K H f
  have l := count_weighted (charges K H) (fun x=>x==j) 1
  simp only [Int.one_mul,List.count_eq_countP,beq_iff_eq] at *
  have a : total (charges K H) f=total (charges K H) (fun x=>if x=j then (1:Int) else 0) := by
    apply total_congr
    intro x _; by_cases eq : x=j <;> simp [f,eq,Ne.symm]
  rw [a,←l] at e
  have b : total (List.range (H+1)) (fun d=>f d*(K d:Int)) =
      total (List.range (H+1)) (fun d=>if j=d then (K d:Int) else 0) := by
    apply total_congr
    intro x _;by_cases eq : j=x <;> simp [f,eq]
  rw [b,range_select] at e
  by_cases eq : j≤H <;> simp [eq,show (j<H+1)↔j≤H by omega] at * <;> omega

/-- Differentiating the genuine graded Kostant partition formula gives the
sum of the positive-multiple root weight multiplicities. The ungraded
multiplicity formula also yields the specialization K(1)=dim V[0]. -/
theorem charge_profile (m : Nat) (W : Mean.CharacterData m) (K : Nat→Nat) (F : Formulas m W K)
    (S : Mean.RootStrings m W) :
    ∃ l : List Nat, (∀j,l.count j=K j) ∧ l.length=Mean.zeroDim W ∧
      Mean.sumNat l id = Mean.sumNat (Mean.allStrings S) id := by
  obtain ⟨A,all⟩ := max_exists (F.weyl.flatMap (raw F)) (degree m)
  obtain ⟨B,tails⟩ := max_exists (Mean.allStrings S) id
  let H := max A B
  have bound (p) (hp : p∈F.weyl) (x) (hx : x∈raw F p) : degree m x≤H :=
    Nat.le_trans (all x (List.mem_flatMap.mpr ⟨p,hp,hx⟩)) (Nat.le_max_left _ _)
  refine ⟨charges K H,?_,?_,?_⟩
  · intro j
    rw [charges_count]
    split
    · rfl
    · rename_i h
      have zero (p) (hp : p∈F.weyl) : (raw F p).countP (fun x=>degree m x=j)=0 := by
        rw [List.countP_eq_zero]
        intro x hx
        have := bound p hp x hx
        simpa using (show degree m x≠j by omega)
      have t := F.graded j
      change (K j:Int)=total F.weyl (fun p=>sign m p*((raw F p).countP (fun x=>degree m x=j):Int)) at t
      rw [total_congr _ (fun p hp=>by rw [zero p hp];simp : ∀ p∈F.weyl,
        sign m p*((raw F p).countP (fun x=>degree m x=j):Int)=0),total_zero] at t
      omega
  · have t := mass F H bound (fun _=>1)
    have h := F.multiplicity (fun _=>0)
    simp only [Int.one_mul] at t
    have size := charges_sum K H (fun _=>1)
    simp only [Int.one_mul,total_one] at size
    rw [total_congr _ (fun p _=>congrArg _ (total_one (raw F p)))] at t
    change (W.mult ((List.finRange _).map (fun _=>0)):Int) = total F.weyl (fun p=>sign m p*((raw F p).length:Int)) at h
    simp only [List.map_const',List.length_finRange] at h
    change (Mean.zeroDim W:Int)=_ at h
    omega
  · have e := charges_sum K H (fun d=>(d:Int))
    rw [←normRoots F H bound] at e
    have upper := strings_exact W S H (fun k hk=>Nat.le_trans (tails k hk) (Nat.le_max_right _ _))
    have conv := total_nat (charges K H) id
    simp only [id_eq] at conv
    unfold Mean.sumNat at upper ⊢
    omega

end MuThree.Affine.Kostant
