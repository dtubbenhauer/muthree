import Std

/-! Exact polarization of the first three Laurent coefficients on any finite,
layered tensor network. Each external word specifies the external letters on
its pieces. Seams in the two copies are summed independently and the free
letters of those copies are required to agree. -/
namespace MuThree.StripMoments

structure Jet where
  constant : Int
  linear : Int
  quadratic : Int
  deriving Repr, DecidableEq

def zero : Jet := ⟨0,0,0⟩
def plus (x y : Jet) : Jet := ⟨x.1+y.1,x.2+y.2,x.3+y.3⟩
def prod (x y : Jet) : Jet :=
  ⟨x.1*y.1,x.1*y.2+x.2*y.1,x.1*y.3+x.2*y.2+x.3*y.1⟩

private theorem pzero (x : Jet) : plus x zero=x ∧ plus zero x=x ∧ prod x zero=zero ∧ prod zero x=zero := by
  cases x; simp [plus,prod,zero]
private theorem plus_swap (a b c d : Jet) : plus (plus a b) (plus c d)=plus (plus a c) (plus b d) := by
  cases a; cases b; cases c; cases d; simp only [plus,Jet.mk.injEq]; omega
private theorem distrib (a b c : Jet) :
    prod a (plus b c)=plus (prod a b) (prod a c) ∧ prod (plus a b) c=plus (prod a c) (prod b c) := by
  cases a; cases b; cases c; simp only [prod,plus,Jet.mk.injEq,Int.mul_add,Int.add_mul]; grind
private theorem prod_swap (a b c d : Jet) :
    prod (prod a b) (prod c d)=prod (prod a c) (prod b d) := by
  cases a; cases b; cases c; cases d
  simp only [prod,Jet.mk.injEq]; constructor <;> grind

def sum {α : Type} : List α → (α → Jet) → Jet
  | [],_ => zero
  | a::l,f => plus (f a) (sum l f)

theorem sum_eq {α : Type} (l : List α) {f g : α → Jet} (h : ∀ a∈l,f a=g a) :
    sum l f = sum l g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [sum,sum,h a (by simp),ih (fun x hx => h x (by simp [hx]))]

private theorem sum_zero {α : Type} (l : List α) : sum l (fun _ => zero)=zero := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [sum,ih,(pzero _).1]

private theorem sum_plus {α : Type} (l : List α) (f g : α → Jet) :
    sum l (fun a => plus (f a) (g a))=plus (sum l f) (sum l g) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [sum,ih]; exact plus_swap _ _ _ _

theorem exchange {α β : Type} (xs : List α) (ys : List β) (f : α → β → Jet) :
    sum xs (fun x => sum ys (f x))=sum ys (fun y => sum xs (fun x => f x y)) := by
  induction xs with
  | nil => exact (sum_zero _).symm
  | cons x xs ih => simp only [sum,ih]; exact (sum_plus _ _ _).symm

theorem sum_left {α : Type} (l : List α) (f : α → Jet) (v : Jet) :
    prod (sum l f) v=sum l (fun i => prod (f i) v) := by
  induction l with
  | nil => exact (pzero _).2.2.2
  | cons a l ih => rw [sum,sum,(distrib _ _ _).2,ih]

theorem sum_right {α : Type} (v : Jet) (l : List α) (f : α → Jet) :
    prod v (sum l f)=sum l (fun i => prod v (f i)) := by
  induction l with
  | nil => exact (pzero _).2.2.1
  | cons a l ih => rw [sum,sum,(distrib _ _ _).1,ih]

private theorem sum_append {α : Type} (l m : List α) (f : α → Jet) :
    sum (l++m) f=plus (sum l f) (sum m f) := by
  induction l with
  | nil => exact (pzero _).2.1.symm
  | cons a l ih =>
    simp only [List.cons_append,sum,ih]
    simp only [plus,Jet.mk.injEq]; omega

private theorem sum_map {α β : Type} (l : List α) (g : α→β) (f : β→Jet) :
    sum (l.map g) f=sum l (fun a => f (g a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,sum,ih]

private theorem sum_flatMap {α β : Type} (l : List α) (g : α→List β) (f : β→Jet) :
    sum (l.flatMap g) f=sum l (fun a => sum (g a) f) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons,sum_append,ih,sum]

structure Layer (State Letter : Type) where
  alphabet : List Letter
  first : Letter → State → State → Jet
  second : Letter → State → State → Jet

def words {I A : Type} : List (Layer I A) → List (List A)
  | [] => [[]]
  | l::ls => l.alphabet.flatMap (fun z => (words ls).map (z::·))

def coordinate {I A : Type} (states : List I) (second : Bool) (terminal : I→Jet) :
    List (Layer I A) → List A → I → Jet
  | [],[],i => terminal i
  | l::ls,z::zs,i => sum states (fun j => prod ((if second then l.second else l.first) z i j)
      (coordinate states second terminal ls zs j))
  | _,_,_ => zero

def mixed {I A : Type} (states : List I) (x y : I→Jet) : List (Layer I A) → I → I → Jet
  | [],i,j => prod (x i) (y j)
  | l::ls,i,j => sum states (fun a => sum states (fun b =>
      prod (sum l.alphabet (fun z => prod (l.first z i a) (l.second z j b)))
        (mixed states x y ls a b)))

/-- For example, setting first=second gives the squared-coordinate moment.
A distinct second layer gives the mixed web/matching contraction. -/
theorem mixed_is_word_sum {I A : Type} (states : List I) (x y : I→Jet)
    (ls : List (Layer I A)) (i j : I) :
    sum (words ls) (fun w => prod (coordinate states false x ls w i) (coordinate states true y ls w j)) =
      mixed states x y ls i j := by
  induction ls generalizing i j with
  | nil => exact (pzero _).1
  | cons l ls ih =>
    rw [words,sum_flatMap]
    simp only [sum_map,coordinate,Bool.false_eq_true,if_false,if_true,sum_left,sum_right]
    have exchange_product (z : A) (w : List A) (a b : I) :=
      prod_swap (l.first z i a) (coordinate states false x ls w a)
        (l.second z j b) (coordinate states true y ls w b)
    simp only [exchange_product]
    rw [mixed]
    calc
      _ = sum l.alphabet (fun z => sum states (fun a => sum states (fun b =>
        prod (prod (l.first z i a) (l.second z j b)) (mixed states x y ls a b)))) := by
          apply sum_eq; intro z _
          conv => rhs; rw [exchange states states]
          rw [exchange]; apply sum_eq; intro a _
          rw [exchange]; apply sum_eq; intro b _
          rw [←sum_right,ih]
      _ = _ := by
        rw [exchange]; apply sum_eq; intro a _
        rw [exchange]; apply sum_eq; intro b _
        rw [sum_left]

def linearMass {I A : Type} (states : List I) (terminal : I→Jet) : List (Layer I A) → I → Jet
  | [],i => terminal i
  | l::ls,i => sum states (fun j =>
      prod (sum l.alphabet (fun z => l.first z i j)) (linearMass states terminal ls j))

theorem linear_is_word_sum {I A : Type} (states : List I) (terminal : I→Jet)
    (ls : List (Layer I A)) (i : I) :
    sum (words ls) (fun w => coordinate states false terminal ls w i)=linearMass states terminal ls i := by
  induction ls generalizing i with
  | nil => exact (pzero _).1
  | cons l ls ih =>
    rw [words,sum_flatMap]
    simp only [sum_map,coordinate,Bool.false_eq_true,if_false]
    calc
      _ = sum l.alphabet (fun z => sum states (fun j => prod (l.first z i j)
                         (linearMass states terminal ls j))) := by
        apply sum_eq; intro z _; rw [exchange]; apply sum_eq; intro j _; rw [←sum_right,ih]
      _ = _ := by rw [linearMass,exchange]; apply sum_eq; intro j _; rw [sum_left]

def difference (a b : Jet) : Jet := ⟨a.1-b.1,a.2-b.2,a.3-b.3⟩
def twice (a : Jet) : Jet := plus a a

theorem squared_difference (a b : Jet) :
    prod (difference a b) (difference a b) =
      plus (difference (prod a a) (twice (prod a b))) (prod b b) := by
  cases a; cases b; simp only [prod,plus,twice,difference,Jet.mk.injEq]; grind

theorem sum_squared_difference {W : Type} (ws : List W) (a b : W→Jet) :
    sum ws (fun i => prod (difference (a i) (b i)) (difference (a i) (b i))) =
    plus (difference (sum ws (fun i => prod (a i) (a i)))
      (twice (sum ws (fun i => prod (a i) (b i))))) (sum ws (fun i => prod (b i) (b i))) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [sum,ih]
    rw [squared_difference]
    simp only [plus,twice,difference,Jet.mk.injEq]; omega

/-- If a canonical coordinate family has its unique constant at its leading
word and that coordinate is exactly one, the degree two of its squared norm
is the sum of the squares of its linear coordinates. -/
theorem quadratic_is_sum_squares {W : Type} (ws : List W) (a : W→Jet)
    (leading : ∀ i∈ws, (a i).constant=0 ∨ (a i).quadratic=0) :
    (sum ws (fun i => prod (a i) (a i))).quadratic=(ws.map (fun i => (a i).linear*(a i).linear)).sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have tail := ih (fun j hj => leading j (by simp [hj]))
    simp only [sum,plus,prod,List.sum_cons,List.map_cons] at tail ⊢
    rw [tail]
    rcases leading w (by simp) with h|h <;> simp [h]

end MuThree.StripMoments
