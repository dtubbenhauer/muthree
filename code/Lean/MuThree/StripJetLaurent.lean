import MuThree.StripAllTopGluing

/-! Projection of genuine Laurent-polynomial coordinates onto the three
highest possible degrees, at a possibly nonzero, state-dependent height. -/
namespace MuThree.StripMass.JetLaurent
open WebMu WebMu.Laurent WebMu.Revised WebMu.Revised.Algebra
open MuThree.StripMoments MuThree.StripMass.LocalMoments

def atHeight (p : Poly) (h : Int) : Jet :=
  ⟨coefficient p h,coefficient p (h-1),coefficient p (h-2)⟩

def below (p : Poly) (h : Int) := ∀ d, h<d → coefficient p d=0

theorem upper_of_raw (p : Laurent) (h : Int) (b : ∀ t∈p,t.1≤h) : below (ofList p) h := by
  intro d hd
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨e,a⟩:=t
    have le := b (e,a) (by simp)
    change e≤h at le
    simp only [coefficient_ofList,coeff,if_neg (show e≠d by omega),Int.zero_add]
    exact ih (fun t ht => b t (by simp [ht]))

theorem total_proj {α : Type} (xs : List α) (f : α→Poly) (h : Int) :
    atHeight (total xs f) h=sum xs (fun i => atHeight (f i) h) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [total_cons,MuThree.StripMoments.sum,←ih]
    simp [atHeight,plus]

theorem total_upper {α : Type} (xs : List α) (f : α→Poly) (h : Int) (b : ∀ i∈xs,below (f i) h) :
    below (total xs f) h := by
  intro d hd
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [total_cons,coefficient_add,b a (by simp) d hd,ih (fun i hi => b i (by simp [hi])),Int.zero_add]

private theorem distrib (x y z : Jet) : prod x (plus y z)=plus (prod x y) (prod x z) := by
  cases x; cases y; cases z; simp only [prod,plus,Int.mul_add,Jet.mk.injEq]; grind

private theorem single_term (p : Laurent) (a b e c : Int) (hp : below (ofList p) a) (he : e≤b) :
    (⟨coeff p (a+b-e)*c,coeff p (a+b-1-e)*c,coeff p (a+b-2-e)*c⟩:Jet)=
      prod (atHeight (ofList p) a) (atomJet (b-e) c) := by
  have above (j : Int) (hj : a<j) : coeff p j=0 := hp j hj
  rcases show b-e=0 ∨ b-e=1 ∨ b-e=2 ∨ 3≤b-e by omega with d|d|d|d
  · simp [prod,atHeight,atomJet,d,show a+b-e=a by omega,show a+b-1-e=a-1 by omega,show a+b-2-e=a-2 by omega]
  · simp [prod,atHeight,atomJet,d,above _ (by omega : a<a+b-e),show a+b-1-e=a by omega,show a+b-2-e=a-1 by omega]
  · simp [prod,atHeight,atomJet,d,above _ (by omega : a<a+b-e),above _ (by omega : a<a+b-1-e),show a+b-2-e=a by omega]
  · simp (disch := omega) [prod,atHeight,atomJet,above,show b-e≠0 by omega,show b-e≠1 by omega,show b-e≠2 by omega]

private theorem tail_jet (q : Laurent) (b e c : Int) :
    atHeight (ofList ((e,c)::q)) b=plus (atomJet (b-e) c) (atHeight (ofList q) b) := by
  simp only [atHeight,coefficient_ofList,coeff,plus,atomJet,Jet.mk.injEq]
  have p : (e=b) ↔ b-e=0 := by omega
  have p₁ : (e=b-1) ↔ b-e=1 := by omega
  have p₂ : (e=b-2) ↔ b-e=2 := by omega
  simp only [p,p₁,p₂,and_self]

theorem product_bounded (p : Poly) (q : Laurent) (a b : Int)
    (hp : below p a) (hq : ∀ t∈q,t.1≤b) :
    below (p*ofList q) (a+b) ∧
    atHeight (p*ofList q) (a+b)=prod (atHeight p a) (atHeight (ofList q) b) := by
  induction p using Quotient.inductionOn with
  | _ p =>
    induction q with
    | nil => simp [below,atHeight,prod]
    | cons t q ih =>
      obtain ⟨e,c⟩:=t
      have eb : e≤b := hq (e,c) (by simp)
      obtain ⟨bt,jt⟩:= ih (fun t ht => hq t (by simp [ht]))
      constructor
      · intro d hd
        change coeff (mul p ((e,c)::q)) d=0
        rw [coeff_mul_cons,show coeff p (d-e)=0 from hp _ (by omega),
          show coeff (mul p q) d=0 from bt _ hd]; simp
      · change atHeight (ofList p * ofList ((e,c)::q)) (a+b) = prod (atHeight (ofList p) a) (atHeight (ofList ((e,c)::q)) b)
        change atHeight (ofList p * ofList q) (a+b) = prod (atHeight (ofList p) a) (atHeight (ofList q) b) at jt
        rw [tail_jet,distrib,←single_term p a b e c hp eb,←jt]
        change atHeight (ofList (mul p ((e,c)::q))) (a+b)=_
        simp only [atHeight,plus,coefficient_ofList,coeff_mul_cons]; rfl

end MuThree.StripMass.JetLaurent
