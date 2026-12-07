import MuThree.StripAllTopGluing

/-! The all-positive conversion on arbitrary signed boundaries. Every valid
positive word has at most one preimage in the signed standard basis, and
the exact coefficient is v to minus the number of reversed fork pairs. -/
namespace MuThree.StripMass.Circuits
open WebMu WebMu.Laurent WebMu.Revised WebMu.Revised.Algebra WebMu.Revised.Bar

def unfork : Signs → WebMu.Word → Option (WebMu.Word × Nat)
  | [],[] => some ([],0)
  | true::s,x::w => (unfork s w).map (fun (u,d) => (x::u,d))
  | false::s,x::y::w => if x=y then none else
      (unfork s w).map (fun (u,d) => ((x+y-1)::u,(if x<y then 0 else 1)+d))
  | _,_ => none

def weightAt (d : Nat) : Poly := ofList (monomial (-(d:Int)))

private theorem add_weights (a b : Nat) : weightAt a * weightAt b=weightAt (a+b) := by
  change ofList (mul (monomial (-(a:Int))) (monomial (-(b:Int))))=_
  simp [weightAt,monomial,mul,shiftScale,Int.add_comm,Int.neg_add]

private theorem weight0 : weightAt 0=1 := rfl

private def yFork : Circuit [false] [true,true] := .down _ _ [(.y,0)] (by decide)
private theorem little_fork : ∀ a x y : Fin 3,
    (evalSparse yFork [a.val]).getD [x.val,y.val] [] =
      (if x.val≠y.val ∧ x.val+y.val-1=a.val then monomial (-(if x.val<y.val then 0 else 1:Int)) else []) := by
  native_decide

private theorem front_valid (n : Nat) (a : Nat) (w : WebMu.Word) (h : validWord (n+1) (a::w)=true) :
    a<3 ∧ validWord n w=true := by
  obtain ⟨hl,ht⟩ := (Bar.validWord_iff _ _).mp h
  exact ⟨ht _ (by simp),(Bar.validWord_iff _ _).mpr
    ⟨by simpa using hl,fun t hm => ht _ (by simp [hm])⟩⟩

/-- Actual matrix entries of the tensor product of the signed-to-positive
fork operations. The formula applies in every Laurent degree. -/
theorem fork_kernel (R : BarReferences) (A : AtomicCoordinates R) (s : Signs) (a w : WebMu.Word)
    (ha : validWord s.length a=true) (hw : validWord (forkSigns s).length w=true) :
    coordinate (fork s) a w = match unfork s w with
      | none => 0 | some (u,d) => if u=a then weightAt d else 0 := by
  induction s generalizing a w with
  | nil =>
    have la := ((Bar.validWord_iff _ _).mp ha).1
    have lw := ((Bar.validWord_iff _ _).mp hw).1
    cases a <;> cases w <;> simp_all [fork,unfork,coordinate,realization_eval_identity,weight0]
  | cons sign s ih =>
    cases a with
    | nil => have := ((Bar.validWord_iff _ _).mp ha).1; simp at this
    | cons t a =>
      obtain ⟨ht,haTail⟩ := front_valid s.length t a ha
      have validT : validWord 1 [t]=true := (Bar.validWord_iff _ _).mpr ⟨rfl,by intro v hv; exact (List.mem_singleton.mp hv) ▸ ht⟩
      cases w with
      | nil => have := ((Bar.validWord_iff _ _).mp hw).1; cases sign <;> simp [forkSigns] at this
      | cons x w =>
        cases sign with
        | true =>
          obtain ⟨hx,hwTail⟩ := front_valid (forkSigns s).length x w hw
          change ofList ((tensorProduct (evalSparse (.identity [true]) [t]) (evalSparse (fork s) a)).getD ([x]++w) [])=_
          rw [tensorProduct_split _ _ _ _ _ (A.circuit_matrix (.identity [true]) [t] validT).1 rfl,realization_eval_identity]
          change (if [t]=[x] then 1 else 0) * coordinate (fork s) a w=_
          rw [ih a w haTail hwTail]
          cases h : unfork s w with
          | none => simp [unfork,h]
          | some p =>
            obtain ⟨u,d⟩:=p
            by_cases he : x=t
            · subst x; by_cases hu : u=a <;> simp [unfork,h,hu]
            · simp [unfork,h,he,Ne.symm he]
        | false =>
          cases w with
          | nil => have := ((Bar.validWord_iff _ _).mp hw).1; simp [forkSigns] at this
          | cons y w =>
            obtain ⟨hx,hwy⟩ := front_valid ((forkSigns s).length+1) x (y::w) hw
            obtain ⟨hy,hwTail⟩ := front_valid (forkSigns s).length y w hwy
            change ofList ((tensorProduct (evalSparse yFork [t]) (evalSparse (fork s) a)).getD ([x,y]++w) [])=_
            rw [tensorProduct_split _ _ _ _ _ (A.circuit_matrix yFork [t] validT).1 rfl,
              little_fork ⟨t,ht⟩ ⟨x,hx⟩ ⟨y,hy⟩]
            change ofList (if x≠y ∧ x+y-1=t then monomial (-(if x<y then 0 else 1:Int)) else []) * coordinate (fork s) a w=_
            rw [ih a w haTail hwTail]
            by_cases he : x=y
            · subst y; simp [unfork]
            by_cases ht' : x+y-1=t
            · cases h : unfork s w with
              | none => simp [unfork,h,he]
              | some p =>
                obtain ⟨u,d⟩:=p
                by_cases hu : u=a <;> by_cases hc : x<y <;>
                  simp [unfork,h,he,hu,ht',hc] <;> first | exact poly_one_mul _ | exact add_weights 1 d
            · cases h : unfork s w with
              | none => simp [unfork,h,he,ht']
              | some p => obtain ⟨u,d⟩:=p; simp [unfork,h,he,ht']

/-- There is no summation between different signed standard coordinates
after all boundary legs are forked. -/
theorem fork_image (R : BarReferences) (A : AtomicCoordinates R) (s : Signs) (m : Tensor)
    (support : Supported s.length m) (w : WebMu.Word) (hw : validWord (forkSigns s).length w=true) :
    ofList ((bindSparse m (evalSparse (fork s))).getD w []) = match unfork s w with
      | none => 0 | some (u,d) => weightAt d * ofList (m.getD u []) := by
  rw [bindSparse_poly,weighted_sparse_reindex m (completeWords s.length) (completeWords_nodup _)
    (fun u hu => (completeWords_mem _ _).mpr (support u hu))
    (fun u => ofList ((evalSparse (fork s) u).getD w []))]
  cases e : unfork s w with
  | none =>
    apply total_eq_zero_of_each
    intro i hi
    have h := fork_kernel R A s i w ((completeWords_mem _ _).mp hi) hw
    change coordinate (fork s) i w * _=_
    rw [h,e]; exact poly_zero_mul _
  | some p =>
    obtain ⟨u,d⟩:=p
    apply Eq.trans (b:=total (completeWords s.length) (fun i => if i=u then weightAt d * ofList (m.getD u []) else 0))
    · apply total_congr_mem
      intro i hi
      have h := fork_kernel R A s i w ((completeWords_mem _ _).mp hi) hw
      change coordinate (fork s) i w * _=_
      rw [h,e]; by_cases eq : i=u <;> simp [eq,Ne.symm]
    rw [total_delta _ (completeWords_nodup _)]
    split
    · rfl
    · rename_i notMem
      have z : ofList (m.getD u [])=0 := by
        apply Classical.byContradiction
        exact fun hn => notMem ((completeWords_mem _ _).mpr (support u hn))
      change 0=weightAt d * ofList (m.getD u [])
      rw [z,poly_mul_zero]

theorem weight_coefficient (k : Nat) (p : Laurent) (d : Int) :
    coefficient (weightAt k * ofList p) d=coeff p (d+k) := by
  change coeff (mul (monomial (-(k:Int))) p) d=_
  simp [monomial,mul,coeff_add,coeff_shiftScale,coeff]

theorem pruned_support (c : Int) (n : Nat) (m : Tensor) (h : Supported n m) :
    Supported n (TruncatedGrowth.pruneMap c m) := by
  intro w hn
  apply h
  intro zero
  apply hn
  rw [TruncatedGrowth.pruneMap_poly]
  apply poly_ext; intro d
  have e := congrArg (fun v => coefficient v d) zero
  change coeff (m.getD w []) d=0 at e
  simp [TruncatedGrowth.coeff_keepAbove,e]

/-- Before a string of forks, discarding all degrees below c preserves every
coefficient in degrees c and higher, for every valid positive word. -/
theorem fork_prune (R : BarReferences) (A : AtomicCoordinates R) (c : Int)
    (s : Signs) (m : Tensor) (h : Supported s.length m) (w : WebMu.Word)
    (hw : validWord (forkSigns s).length w=true) (d : Int) (hd : c≤d) :
    coeff ((bindSparse (TruncatedGrowth.pruneMap c m) (evalSparse (fork s))).getD w []) d =
      coeff ((bindSparse m (evalSparse (fork s))).getD w []) d := by
  change coefficient (ofList _) d=coefficient (ofList _) d
  rw [fork_image R A s _ (pruned_support c _ m h) w hw,fork_image R A s m h w hw]
  cases e : unfork s w with
  | none => rfl
  | some p =>
    obtain ⟨u,k⟩:=p
    simp only [weight_coefficient]
    exact TruncatedGrowth.pruneMap_agrees c m u _ (by omega)

end MuThree.StripMass.Circuits
