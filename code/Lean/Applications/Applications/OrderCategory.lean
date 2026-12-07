import Mathlib.CategoryTheory.Idempotents.Biproducts
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Tactic

/-! The categorical meaning of the two integral-order field fibers. All
independence and nonisomorphism assertions use actual Mathlib biproducts,
endomorphisms and the idempotent completion. -/
noncomputable section
namespace MuThree.Application.OrderCategory
open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents
open CategoryTheory.Category

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A decomposition supplies its projection onto the first summand. If
every idempotent is trivial, compressing that projection to either
summand forces the identity there to vanish. -/
theorem indecomposable_of_idempotents [HasBinaryBiproducts C] (X : C) (nz : (𝟙 X : End X)≠0)
    (test : ∀e : End X,e*e=e → e=0 ∨ e=1) : Indecomposable X := by
  refine ⟨fun h=>nz ((IsZero.iff_id_eq_zero X).mp h),?_⟩
  intro Y Z e
  let inc : Y⟶X := biprod.inl ≫ e.inv
  let pr : X⟶Y := e.hom ≫ biprod.fst
  have retr : inc ≫ pr=𝟙 Y := by simp [inc,pr]
  let a : End X := pr ≫ inc
  have square : a*a=a := by change (pr ≫ inc) ≫ pr ≫ inc=pr ≫ inc; rw [assoc,←assoc inc,retr,id_comp]
  rcases test a square with h|h
  · left; apply (IsZero.iff_id_eq_zero _).mpr
    have z:=congrArg (fun f : End X=>inc ≫ f ≫ pr) h
    change inc ≫ (pr ≫ inc) ≫ pr=inc ≫ 0 ≫ pr at z
    simpa [←assoc,retr] using z
  · right;apply (IsZero.iff_id_eq_zero _).mpr
    have z:=congrArg (fun f : End X=>(biprod.inr : Z⟶Y⊞Z) ≫ e.inv ≫ f ≫ e.hom ≫ biprod.snd) h
    change _=(_ ≫ e.inv ≫ 𝟙 X ≫ e.hom ≫ _) at z
    simpa [a,pr,inc] using z.symm

/-- The maps witnessing a retraction identify its actual target with
the corresponding formal summand. -/
def matchingIso {R : C} (P : Karoubi C) (i : R⟶P.X) (p : P.X⟶R)
    (retract : i≫p=𝟙 R) (projector : p≫i=P.p) : (toKaroubi C).obj R ≅ P where
  hom := ⟨i,by change 𝟙 R ≫ i ≫ P.p=i;rw [id_comp,←projector,←assoc,retract,id_comp]⟩
  inv := ⟨p,by change P.p ≫ p ≫ 𝟙 R=p;rw [comp_id,←projector,assoc,retract,comp_id]⟩
  hom_inv_id := Karoubi.hom_ext _ _ retract
  inv_hom_id := Karoubi.hom_ext _ _ projector

variable {K : Type} [Field K]

private def support (right : Bool) : K×K := if right then (0,1) else (1,0)

private theorem support_nonzero (b : Bool) : support (K:=K) b≠0 := by cases b <;> simp [support]

private theorem idempotent_field {x : K} (h : x*x=x) : x=0 ∨ x=1 := by
  have p : x*(x-1)=0 := by rw [mul_sub,h,mul_one,sub_self]
  exact (mul_eq_zero.mp p).imp_right sub_eq_zero.mp

private theorem support_test (b : Bool) (x : K×K) (h : x*x=x) (keep : x*support b=x) : x=0 ∨ x=support b := by
  obtain ⟨x,y⟩:=x
  have hx:=idempotent_field (congrArg Prod.fst h)
  have hy:=idempotent_field (congrArg Prod.snd h)
  cases b with
  | false => have y0 : y=0 := by simpa [support] using (congrArg Prod.snd keep).symm
             rcases hx with rfl|rfl <;> subst y <;> simp [support]
  | true => have x0 : x=0 := by simpa [support] using (congrArg Prod.fst keep).symm
            rcases hy with rfl|rfl <;> subst x <;> simp [support]

/-- A factor supported on one coordinate of an endomorphism K×K has
the identity as its only nonzero idempotent. -/
theorem factor_indecomposable [HasFiniteBiproducts C] (P : Karoubi C) (E : End P.X ≃+* K×K)
    (b : Bool) (axis : E P.p=support b) : Indecomposable P := by
  apply indecomposable_of_idempotents
  · intro h
    have z : P.p=0 := congrArg Karoubi.Hom.f h
    exact support_nonzero b (axis.symm.trans ((congrArg E z).trans (map_zero E)))
  · intro e square
    let x : End P.X := e.f
    have sq : x*x=x := congrArg Karoubi.Hom.f square
    let p : End P.X := P.p
    have keep : x*p=x := Karoubi.p_comp e
    have val := support_test b (E x) (by rw [←map_mul,sq]) (by rw [←axis,←map_mul,keep])
    rcases val with zero|one
    · exact Or.inl (Karoubi.hom_ext _ _ (E.injective (zero.trans (map_zero E).symm)))
    · exact Or.inr (Karoubi.hom_ext _ _ (E.injective (one.trans axis.symm)))

/-- The sandwich describing a morphism between the two different axes
is zero; consequently they cannot be isomorphic. -/
theorem complementary [HasFiniteBiproducts C] (P : Karoubi C) (E : End P.X ≃+* K×K)
    (axis : E P.p=(1,0)) : Indecomposable P ∧ Indecomposable P.complement ∧
    ¬Nonempty (P ≅ P.complement) ∧ Nonempty ((toKaroubi C).obj P.X ≅ P ⊞ P.complement) := by
  have other : E P.complement.p=(0,1) := by
    let p : End P.X := P.p
    change E (1-p)=(0,1)
    rw [map_sub,map_one,axis];ext <;> simp
  have pin:=factor_indecomposable P E false axis
  have qin:=factor_indecomposable P.complement E true other
  refine ⟨pin,qin,?_,⟨P.decomposition.symm⟩⟩
  rintro ⟨f⟩
  let a : End P.X := f.hom.f
  let p : End P.X := P.p
  let q : End P.X := P.complement.p
  have ha : q*a*p=a := f.hom.comm
  have eqn:=congrArg E ha
  rw [map_mul,map_mul,other,axis] at eqn
  have za : a=0 := E.injective (by rw [←eqn,map_zero];ext <;> simp)
  have zero : f.hom=0 := Karoubi.hom_ext _ _ za
  have id0:=f.hom_inv_id
  rw [zero,zero_comp] at id0
  exact pin.1 ((IsZero.iff_id_eq_zero _).mpr id0.symm)

end MuThree.Application.OrderCategory
