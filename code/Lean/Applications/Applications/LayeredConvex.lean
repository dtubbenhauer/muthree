import Applications.LayeredInterval

/-! A permutation between two padded endpoints must have the same prefix.
The remaining positions are the unused coordinate indices, giving the
inverse to the interval pattern embedding. -/
noncomputable section
namespace MuThree.Application.Layered
open MuThree.Application.PermutationRank
open scoped BigOperators

private theorem step_rank {D : ℕ} (v : Perm D) (i : Fin D) (s : ℕ) :
    rank v (i.val+1) s=rank v i.val s + if (v i).val<s then 1 else 0 := by
  classical
  have eqn (t : Fin D) :
      (if t.val < i.val+1 ∧ (v t).val<s then 1 else 0) =
      (if t.val < i.val ∧ (v t).val<s then 1 else 0) +
      (if t=i then (if (v i).val<s then 1 else 0) else 0) := by
    by_cases h : t=i
    · subst t; simp
    · have ne : t.val≠i.val := fun c=>h (Fin.ext c)
      split_ifs <;> omega
  simp only [rank,eqn,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]

private theorem rank_prefix (k D : ℕ) (f : D≤3*k) (x y : Perm D) (w : Perm (3*k))
    (lo : Bruhat (pad k D f x) w) (hi : Bruhat w (pad k D f y)) (r s : ℕ) (hr : r≤3*k-D) :
    rank w r s=rank (pad k D f x) r s := by
  have l := lo r s
  have u := hi r s
  have zero (v : Perm D) : rank v (r-(3*k-D)) (unusedCut D s)=0 := by
    simp [Nat.sub_eq_zero_of_le hr,rank]
  rw [pad_rank,zero] at l u ⊢
  omega

theorem trapped_prefix (k D : ℕ) (f : D≤3*k) (x y : Perm D) (w : Perm (3*k))
    (lo : Bruhat (pad k D f x) w) (hi : Bruhat w (pad k D f y)) (i : Fin (3*k-D)) :
    w (shuffle f (.inl i))=layered k (shuffle f (.inl i)) := by
  let t := shuffle f (.inl i)
  have it : t.val=i.val := rfl
  have eqn (s : ℕ) := rank_prefix k D f x y w lo hi (t.val+1) s (by have := i.isLt; omega)
  have prev (s : ℕ) := rank_prefix k D f x y w lo hi t.val s (by have := i.isLt; omega)
  have compare (s : ℕ) : (w t).val<s ↔ (pad k D f x t).val<s := by
    have h := eqn s
    rw [step_rank,step_rank,prev] at h
    split_ifs at h <;> omega
  rw [←fixed_prefix k D f x i]
  change w t=pad k D f x t
  apply Fin.ext
  have h := compare ((w t).val+1)
  have b := compare ((pad k D f x t).val+1)
  omega

private theorem suffix_from_sum {A B : Type} (u : Equiv.Perm (A ⊕ B))
    (fixes : ∀a : A,u (.inl a)=.inl a) :
    ∃v : Equiv.Perm B,u=Equiv.sumCongr (Equiv.refl A) v := by
  classical
  have stay (c : B) : ∃d : B,u (.inr c)=.inr d := by
    cases h : u (.inr c) with
    | inl a =>
      have impossible := u.injective (h.trans (fixes a).symm)
      cases impossible
    | inr b => exact ⟨b,rfl⟩
  let v : B→B := fun c => (stay c).choose
  have use (c : B) : u (.inr c)=.inr (v c) := (stay c).choose_spec
  have inj : Function.Injective v := by
    intro a b h
    exact Sum.inr.inj (u.injective ((use a).trans ((congrArg Sum.inr h).trans (use b).symm)))
  have sur : Function.Surjective v := by
    intro b
    obtain ⟨p,h⟩ := u.surjective (.inr b)
    cases p with
    | inl a => rw [fixes] at h; cases h
    | inr a => exact ⟨a,Sum.inr.inj ((use _).symm.trans h)⟩
  refine ⟨Equiv.ofBijective v ⟨inj,sur⟩,Equiv.ext ?_⟩
  rintro (a|b)
  · exact fixes a
  · exact use b

theorem interval_image (k D : ℕ) (f : D≤3*k) (x y : Perm D) (w : Perm (3*k))
    (lo : Bruhat (pad k D f x) w) (hi : Bruhat w (pad k D f y)) :
    ∃v : Perm D,pad k D f v=w ∧ Bruhat x v ∧ Bruhat v y := by
  let base := prefixChart k D f
  let eqv := shuffle f
  let u := eqv.trans (w.trans (base.symm.trans eqv.symm))
  have fixed (a : Fin (3*k-D)) : u (.inl a)=.inl a := by
    change eqv.symm (base.symm (w (shuffle f (.inl a))))=.inl a
    rw [trapped_prefix k D f x y w lo hi]
    have hh : base (shuffle f (.inl a))=layered k (shuffle f (.inl a)) := by
      simp [base,prefixChart,suffixPerm]
    rw [←hh,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  obtain ⟨v,eq⟩ := suffix_from_sum u fixed
  have right : pad k D f v=w := by
    apply Equiv.ext
    intro j
    have e := Equiv.congr_fun eq (eqv.symm j)
    change eqv.symm (base.symm (w (eqv (eqv.symm j)))) =
      Equiv.sumCongr (Equiv.refl _) v (eqv.symm j) at e
    rw [Equiv.apply_symm_apply] at e
    have same := congrArg (fun t=>base (eqv t)) e
    simpa [pad,suffixPerm,eqv,base] using same.symm
  refine ⟨v,right,(pad_bruhat k D f x v).mp ?_,(pad_bruhat k D f v y).mp ?_⟩
  all_goals rwa [right]

end MuThree.Application.Layered
