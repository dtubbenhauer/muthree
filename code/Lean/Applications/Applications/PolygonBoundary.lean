import Applications.PolygonCorners
import Applications.PolygonPrisms

/-! Distinct actual boundary sides are in bijection with the corners of
the dissection. Following the original corner onto the next ear strictly
increases its cell index, so the walk terminates at an exposed side. -/
noncomputable section
namespace MuThree.Application.Polygon
open scoped BigOperators

private def avoids {A X : Type} [Fintype A] [Fintype X] (f : A→X) (x : X) := ∀a,x≠f a

private theorem complement {A X : Type} [Fintype A] [Fintype X] (f : A→X) (inj : Function.Injective f)
    (p : X→Prop) [Fintype {x//p x}] (hp : ∀x,p x ↔ avoids f x) :
    Fintype.card {x//p x} + Fintype.card A=Fintype.card X := by
  classical
  have shared : Fintype.card {x//p x}=Fintype.card {x : X // x∉Set.range f} := by
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro x
    simp only [hp,avoids,Set.mem_range,not_exists,ne_eq,eq_comm]
  rw [shared,Fintype.card_subtype_compl]
  have card := Fintype.card_congr (Equiv.ofInjective f inj)
  change Fintype.card A=Fintype.card (Set.range f) at card
  rw [←card]
  exact Nat.sub_add_cancel (Fintype.card_le_of_injective f inj)

instance seedFintype {n} (T : Dissection n) : Fintype (Seed T) := by classical unfold Seed; infer_instance
instance exposedFintype {n} (T : Dissection n) : Fintype (Exposed T) := by classical unfold Exposed; infer_instance
instance edgeFintype {n} (T : Dissection n) : Fintype (ActualEdge T) := by classical unfold ActualEdge; infer_instance

private theorem sides_card {n} (T : Dissection n) : Fintype.card (Side T.excess)=perimeterSum T := by
  simp only [Side,Fintype.card_sigma,Fintype.card_fin,perimeterSum,←List.ofFn_eq_map,List.sum_ofFn]

private theorem child_inj {n} (T : Dissection n) : Function.Injective (childSide (e:=T.excess)) := by
  intro a b h
  exact Fin.ext (by simpa [childSide,child] using congrArg (fun s : Side T.excess=> s.1.val) h)

def cuts {n} (T : Dissection n) : Fin n × Bool → Side T.excess
  | (j,false) => childSide j
  | (j,true) => T.parent j

def old {n} (T : Dissection n) : Fin n × Bool → Side T.excess
  | (j,false) => childSide j
  | (j,true) => rimStart T j

theorem exposed_card {n} (T : Dissection n) : Fintype.card (Exposed T)+2*n=perimeterSum T := by
  have inj : Function.Injective (cuts T) := by
    rintro ⟨j,a⟩ ⟨s,b⟩ h
    cases a <;> cases b
    · exact Prod.ext (child_inj T h) rfl
    · exact (T.free s j h.symm).elim
    · exact (T.free j s h).elim
    · exact Prod.ext (T.distinct h) rfl
  have e := complement (cuts T) inj (fun s => (∀j : Fin n,s≠childSide j) ∧ (∀j : Fin n,s≠T.parent j))
    (fun s => by
      constructor
      · rintro ⟨a,b⟩ ⟨j,sw⟩; cases sw <;> first | exact a _ | exact b _
      · intro h; exact ⟨fun j => h (j,false),fun j => h (j,true)⟩)
  simpa [Exposed,sides_card,Nat.mul_comm] using e

theorem edges_card {n} (T : Dissection n) : Fintype.card (ActualEdge T)+n=perimeterSum T := by
  classical
  have q := complement (childSide (e:=T.excess)) (child_inj T)
    (fun s => ∀j : Fin n,s≠childSide j) (fun _=>Iff.rfl)
  simpa [ActualEdge,sides_card] using q

theorem seeds_card {n} (T : Dissection n) : Fintype.card (Seed T)+2*n=perimeterSum T := by
  classical
  have inj : Function.Injective (old T) := by
    rintro ⟨j,a⟩ ⟨s,b⟩ h
    have ids := congrArg (fun x : Side T.excess=>x.1.val) h
    have val := congrArg (fun x : Side T.excess=>x.2.val) h
    cases a <;> cases b <;> simp [old,childSide,rimStart,child] at ids val
    all_goals exact Prod.ext (Fin.ext ids) rfl
  have e := complement (old T) inj (fun s : Side T.excess=>s.1.val=0 ∨ 2≤s.2.val) (fun s => by
    constructor
    · intro h ⟨j,sw⟩ eqn
      have i := congrArg (fun x : Side T.excess=>x.1.val) eqn
      have v := congrArg (fun x : Side T.excess=>x.2.val) eqn
      cases sw <;> simp [old,childSide,rimStart,child] at i v <;> omega
    · intro h
      by_contra! bad
      have hn : s.1.val≠0 := fun eqn=>bad (Or.inl eqn)
      have small : ¬2≤s.2.val := fun l=>bad (Or.inr l)
      let j := previous s.1 hn
      have id : child j=s.1 := child_previous .. 
      by_cases z : s.2.val=0
      · apply h (j,false)
        apply Sigma.ext id.symm
        apply (Fin.heq_ext_iff (congrArg (size T.excess) id.symm)).mpr
        exact z
      · apply h (j,true)
        apply Sigma.ext id.symm
        apply (Fin.heq_ext_iff (congrArg (size T.excess) id.symm)).mpr
        change s.2.val=1
        omega)
  simpa [Seed,sides_card,Nat.mul_comm] using e

private theorem find_exposed {n} (T : Dissection n) (s : ActualEdge T) :
    ∃r : Exposed T,origin T r.val=origin T s.val := by
  classical
  by_cases h : ∃j,s.val=T.parent j
  · obtain ⟨j,hj⟩ := h
    have fresh : ∀a : Fin n,rimStart T j≠childSide a := by
      intro a eqn
      have b := congrArg (fun x : Side T.excess=>x.2.val) eqn
      contradiction
    obtain ⟨r,eqn⟩ := find_exposed T ⟨rimStart T j,fresh⟩
    exact ⟨r,eqn.trans ((shared_end T j).trans (congrArg (origin T) hj.symm))⟩
  · exact ⟨⟨s.val,s.property,fun j eqn => h ⟨j,eqn⟩⟩,rfl⟩
termination_by n-s.val.1.val
decreasing_by
  have old := T.earlier j
  have id := congrArg (fun a : Side T.excess=>a.1.val) hj
  change s.val.1.val=(T.parent j).1.val at id
  have := j.isLt
  change n-(j.val+1)<n-s.val.1.val
  omega

def outerCorner {n} (T : Dissection n) : Exposed T ≃ Seed T := by
  let v := fun e : Exposed T=>origin T e.val
  have sur : Function.Surjective v := by
    intro x
    have not_in (j : Fin n) : x.val≠childSide j := by
      intro eqn
      have pair := x.property
      rw [eqn] at pair
      simp [childSide,child] at pair
    obtain ⟨r,h⟩ := find_exposed T ⟨x.val,not_in⟩
    exact ⟨r,h.trans (seed_origin x)⟩
  have card : Fintype.card (Exposed T)=Fintype.card (Seed T) := by
    have e := exposed_card T; have s := seeds_card T; omega
  exact Equiv.ofBijective v ((Fintype.bijective_iff_surjective_and_card v).mpr ⟨sur,card⟩)

end MuThree.Application.Polygon
