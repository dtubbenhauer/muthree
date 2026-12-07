import MuThree.Flags

/-! Lemma 4F.1, pp. 23–24, lines 1755–1774. An additive linear functor
that kills the complementary summand reads the scalar on the same surviving
summand. This supplies the compatibility used in shared_integral_scalars. -/
namespace MuThree.Flags

structure LinearCat (K : Type) where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ {X}, Hom X X
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  assoc : ∀ {W X Y Z} (a : Hom Y Z) (b : Hom X Y) (c : Hom W X),
    comp (comp a b) c = comp a (comp b c)
  id_comp : ∀ {X Y} (a : Hom X Y), comp id a=a
  comp_id : ∀ {X Y} (a : Hom X Y), comp a id=a
  zero : ∀ {X Y}, Hom X Y
  add : ∀ {X Y}, Hom X Y → Hom X Y → Hom X Y
  add_zero : ∀ {X Y} (a : Hom X Y), add a zero=a
  zero_comp : ∀ {X Y Z} (a : Hom X Y), comp (zero : Hom Y Z) a=zero
  comp_zero : ∀ {X Y Z} (a : Hom Y Z), comp a (zero : Hom X Y)=zero
  scale : K → {X Y : Obj} → Hom X Y → Hom X Y
  comp_scale : ∀ {X Y Z} (c : K) (a : Hom Y Z) (b : Hom X Y), comp a (scale c b)=scale c (comp a b)

  scale_comp : ∀ {X Y Z} (c : K) (a : Hom Y Z) (b : Hom X Y), comp (scale c a) b=scale c (comp a b)

structure LinearMap (C D : LinearCat K) where
  obj : C.Obj → D.Obj
  map : {X Y : C.Obj} → C.Hom X Y → D.Hom (obj X) (obj Y)
  id : ∀ X, map (C.id (X:=X))=D.id
  comp : ∀ {X Y Z} (a : C.Hom Y Z) (b : C.Hom X Y), map (C.comp a b)=D.comp (map a) (map b)
  add : ∀ {X Y} (a b : C.Hom X Y), map (C.add a b)=D.add (map a) (map b)
  scale : ∀ {X Y} (c : K) (a : C.Hom X Y), map (C.scale c a)=D.scale c (map a)

structure GenericSplit (C : LinearCat K) (X : C.Obj) where
  S : C.Obj
  T : C.Obj
  i : C.Hom S X
  p : C.Hom X S
  j : C.Hom T X
  q : C.Hom X T
  sectionS : C.comp p i=C.id
  sectionT : C.comp q j=C.id
  sum : C.add (C.comp i p) (C.comp j q)=C.id

theorem surviving_retract {C D : LinearCat K} {X} (B : GenericSplit C X) (F : LinearMap C D)
    (killed : F.map (C.id (X:=B.T)) = D.zero) :
    D.comp (F.map B.i) (F.map B.p) = D.id := by
  have dead : F.map B.j = D.zero := by
    calc
      F.map B.j = F.map (C.comp B.j C.id) := congrArg F.map (C.comp_id B.j).symm
      _ = D.zero := by rw [F.comp,killed,D.comp_zero]
  have total := congrArg F.map B.sum
  rwa [F.add,F.comp,F.comp,dead,D.zero_comp,D.add_zero,F.id] at total

theorem scalar_on_survivor {C D : LinearCat K} {X} (B : GenericSplit C X) (F : LinearMap C D)
    (killed : F.map (C.id (X:=B.T)) = D.zero) (f : C.Hom X X) (c : K)
    (onS : C.comp B.p (C.comp f B.i)=C.scale c C.id) :
    F.map f = D.scale c D.id := by
  have H := surviving_retract B F killed
  have mid := congrArg F.map onS
  rw [F.comp,F.comp,F.scale,F.id] at mid
  calc
    F.map f = D.comp (D.comp (F.map B.i) (F.map B.p))
      (D.comp (F.map f) (D.comp (F.map B.i) (F.map B.p))) := by rw [H,D.id_comp,D.comp_id]
    _ = D.comp (F.map B.i) (D.comp (D.comp (F.map B.p) (D.comp (F.map f) (F.map B.i))) (F.map B.p)) := by
      simp only [D.assoc]
    _ = D.scale c D.id := by rw [mid,D.scale_comp,D.id_comp,D.comp_scale,H]

/-- The two functors can have different targets. Both recover the same
scalar for every integral pair once their generic images contain the
same simple summand and the other summands die. The second functor may
be the composite of a contravariant functor with the opposite category. -/
theorem common_summand_ideals {C D E : LinearCat K} {X : C.Obj}
    (B : GenericSplit C X) (F : LinearMap C D) (G : LinearMap C E)
    (killF : F.map (C.id (X:=B.T)) = D.zero) (killG : G.map (C.id (X:=B.T)) = E.zero)
    (schur : ∀ f : C.Hom B.S B.S, ∃ c : K, f=C.scale c C.id)
    (faithF : ∀ {a b : K}, D.scale a (D.id (X:=F.obj X))=D.scale b D.id → a=b)
    (faithG : ∀ {a b : K}, E.scale a (E.id (X:=G.obj X))=E.scale b E.id → a=b)
    {U V U₁ V₁ U₂ V₂ O : Type} (u₁ : U → U₁) (v₁ : V → V₁) (u₂ : U → U₂) (v₂ : V → V₂)
    (hu₁ : ∀ a, ∃ u, u₁ u=a) (hv₁ : ∀ a, ∃ v, v₁ v=a)
    (hu₂ : ∀ a, ∃ u, u₂ u=a) (hv₂ : ∀ a, ∃ v, v₂ v=a)
    (s₁ : U₁ → V₁ → O) (s₂ : U₂ → V₂ → O) (ι : O → K)
    (inclusion : ∀ {x y}, ι x=ι y → x=y)
    (genericComposite : U → V → C.Hom X X)
    (baseF : ∀ u v, F.map (genericComposite u v)=D.scale (ι (s₁ (u₁ u) (v₁ v))) D.id)
    (baseG : ∀ u v, G.map (genericComposite u v)=E.scale (ι (s₂ (u₂ u) (v₂ v))) E.id)
    (a : O) : values s₁ a ↔ values s₂ a := by
  apply shared_integral_scalars u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ s₁ s₂ ι inclusion _ a
  intro u v
  let f := genericComposite u v
  obtain ⟨c,hc⟩ := schur (C.comp B.p (C.comp f B.i))
  exact (faithF ((baseF u v).symm.trans (scalar_on_survivor B F killF f c hc))).trans
    (faithG ((scalar_on_survivor B G killG f c hc).symm.trans (baseG u v)))

end MuThree.Flags
