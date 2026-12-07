import MuThree.AffineHecke
import MuThree.AffineKostka

namespace MuThree.Affine.Windows

/-- Finite Weyl permutation in one-line conventions. The permutation proof
records that all residues occur once, also for summing windings. -/
structure Perm (n : Nat) where
  f : Fin n → Fin n
  g : Fin n → Fin n
  gf : ∀ i, g (f i)=i
  fg : ∀ i, f (g i)=i
  perm : ((List.finRange n).map f).Perm (List.finRange n)

@[ext] theorem Perm.ext_f {a b : Perm n} (h : ∀ i, a.f i=b.f i) : a=b := by
  have e : a.f=b.f := funext h
  have d : a.g=b.g := funext fun i => by
    have h₁ := a.gf (b.g i)
    rw [e,b.fg] at h₁
    exact h₁
  cases a; cases b; simp_all

def Perm.one (n : Nat) : Perm n := ⟨id,id,fun _ => rfl,fun _ => rfl,by simp⟩

def Perm.mul (a b : Perm n) : Perm n where
  f := a.f ∘ b.f
  g := b.g ∘ a.g
  gf i := by simp [a.gf,b.gf]
  fg i := by simp [a.fg,b.fg]
  perm := by simpa [List.map_map] using (List.Perm.map a.f b.perm).trans a.perm

def Perm.inv (a : Perm n) : Perm n where
  f := a.g
  g := a.f
  gf := a.fg
  fg := a.gf
  perm := by
    have h := (List.Perm.map a.g a.perm).symm
    simpa [List.map_map,Function.comp_def,a.gf] using h

def Perm.reverse (n : Nat) : Perm n where
  f := Fin.rev
  g := Fin.rev
  gf := Fin.rev_rev
  fg := Fin.rev_rev
  perm := by rw [←List.finRange_reverse]; exact List.reverse_perm _

private def isum : List Int → Int
  | [] => 0
  | x::xs => x+isum xs

private theorem perm_sum {xs ys : List Int} (p : xs.Perm ys) : isum xs=isum ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [isum,ih]
  | swap => simp [isum]; omega
  | trans _ _ h j => exact h.trans j

private theorem neg_sum (l : List Int) : isum (l.map fun i => -i) = -isum l := by
  induction l with
  | nil => simp [isum]
  | cons x xs ih => simp [isum,ih]; omega

def windSum {n : Nat} (w : Fin n → Int) : Int := isum ((List.finRange n).map w)

private theorem perm_sum_fn (p : Perm n) (w : Fin n → Int) : windSum (w ∘ p.f)=windSum w := by
  simpa [windSum,List.map_map] using perm_sum (List.Perm.map w p.perm)

/-- A window w(1),...,w(n) of the affine symmetric group represented by
its finite permutation of residues and its zero-sum integral winding vector. -/
structure Window (n : Nat) where
  residue : Perm n
  winding : Fin n → Int
  balanced : windSum winding = 0

@[ext] theorem Window.ext_data {a b : Window n} (h : ∀i, a.residue.f i=b.residue.f i)
    (k : ∀i, a.winding i=b.winding i) : a=b := by
  have e := Perm.ext_f h
  have d := funext k
  cases a; cases b; simp_all

/-- Invert the actual periodic bijection of residues and windings. -/
def Window.inverse (w : Window n) : Window n where
  residue := w.residue.inv
  winding i := -w.winding (w.residue.g i)
  balanced := by
    unfold windSum
    rw [show (List.finRange n).map (fun i => -w.winding (w.residue.g i)) =
      (((List.finRange n).map w.residue.inv.f).map w.winding).map (fun x => -x) by
        simp only [List.map_map]; rfl, neg_sum]
    rw [perm_sum (w.residue.inv.perm.map w.winding)]
    change -windSum w.winding = 0
    rw [w.balanced]; rfl

def entry (a : Window n) (i : Fin n) : Int := (a.residue.f i).val+1+(n:Int)*a.winding i

def left (a : Perm n) (w : Window n) : Window n :=
  ⟨a.mul w.residue,w.winding,w.balanced⟩

def right (w : Window n) (a : Perm n) : Window n :=
  ⟨w.residue.mul a,w.winding ∘ a.f,(perm_sum_fn _ _).trans w.balanced⟩

def finiteElement (p : Perm n) : Window n :=
  ⟨p,fun _ => 0,by
    unfold windSum
    generalize List.finRange n = xs
    induction xs with
    | nil => rfl
    | cons _ _ ih => simp [isum,ih]⟩

def lambda (m : Nat) (i : Fin (2*m+1)) : Int :=
  (m:Int)-i.val - (if i.val=0 then 1 else 0) + (if i.val=2*m then 1 else 0)

theorem shift_matches (m : Nat) (i : Fin (2*m+1)) :
    lambda m i + ((m:Int)-1) = shiftedShape m i.val := by
  simp only [lambda,shiftedShape]; omega

theorem lambda_balanced (m : Nat) : windSum (lambda m) = 0 := by
  have anti (i : Fin (2*m+1)) : lambda m i.rev = -lambda m i := by
    have := i.isLt
    unfold lambda
    rw [Fin.val_rev]
    repeat' split <;> omega
  have h := perm_sum_fn (Perm.reverse (2*m+1)) (lambda m)
  have eq : lambda m ∘ (Perm.reverse (2*m+1)).f = (fun i => - lambda m i) := funext anti
  rw [eq] at h
  have neg : windSum (fun i => - lambda m i) = - windSum (lambda m) := by
    simpa [windSum,List.map_map] using neg_sum ((List.finRange (2*m+1)).map (lambda m))
  omega

def translation (m : Nat) : Window (2*m+1) := ⟨Perm.one _,lambda m,lambda_balanced m⟩

/-- Evaluate a word in the affine simple reflections on the integer line,
with s_0 swapping 0 and 1 periodically. -/
def simple (n s : Nat) (z : Int) :=
  if z % n = (s:Int) % n then z+1
  else if z % n = ((s:Int)+1) % n then z-1 else z

def actWord (n : Nat) : List Nat → Int → Int
  | [], z => z
  | s::ss, z => simple n s (actWord n ss z)

def Represents (w : Window n) (word : List Nat) : Prop :=
  (∀ s∈word, s<n) ∧ ∀ i : Fin n, actWord n word (i.val+1) = entry w i

def Reduced (w : Window n) (word : List Nat) : Prop :=
  Represents w word ∧ ∀ other, Represents w other → word.length ≤ other.length

def Bruhat (x y : Window n) : Prop :=
  ∃ lower upper : List Nat, lower.Sublist upper ∧ Reduced y upper ∧ Represents x lower

def inCoset (m : Nat) (c : Window (2*m+1)) : Prop :=
  ∃ x y, c = left x (right (translation m) y)

/-- Every two members of W_f t_lambda W_f differ by left and right finite
factors, proved on residues and windings. -/
theorem same_coset {m : Nat} {c t : Window (2*m+1)} (hc : inCoset m c) (ht : inCoset m t) :
    ∃ a b, t = left a (right c b) := by
  obtain ⟨u,v,rfl⟩ := hc
  obtain ⟨x,y,rfl⟩ := ht
  refine ⟨x.mul u.inv, v.inv.mul y,?_⟩
  apply Window.ext_data <;> intro i <;>
    simp [left,right,Perm.mul,Perm.inv,u.gf,v.fg]

private theorem closed_left {m : Nat} {c : Window (2*m+1)} (hc : inCoset m c) (p : Perm (2*m+1)) :
    inCoset m (left p c) := by
  obtain ⟨a,b,rfl⟩ := hc
  exact ⟨p.mul a,b,by apply Window.ext_data <;> intro i <;> rfl⟩

private theorem nonfinite {m : Nat} (hm : 2≤m) {c : Window (2*m+1)} (hc : inCoset m c) (p : Perm (2*m+1)) :
    finiteElement p ≠ c := by
  obtain ⟨x,y,rfl⟩ := hc
  intro eq
  let j : Fin (2*m+1) := ⟨0,by omega⟩
  have h := congrArg (fun t : Window (2*m+1) => t.winding (y.g j)) eq
  simp [finiteElement,left,right,translation,y.fg,lambda,j,show 0≠2*m by omega] at h
  omega

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*factorial n

/-- Extend the one-line window to Z by periodicity. -/
def value (m : Nat) (w : Window (2*m+1)) (z : Int) : Int :=
  let N := (2*m+1:Int)
  let r := (z-1)%N
  let i : Fin (2*m+1) := ⟨r.toNat,by
    have pos : 0<N := by dsimp [N]; omega
    have lt := Int.emod_lt_of_pos (z-1) pos
    dsimp [r,N] at *
    omega⟩
  entry w i + ((z-1)/N)*N

def RightSimple (m s : Nat) (x y : Window (2*m+1)) : Prop :=
  ∀ i : Fin (2*m+1), entry y i = value m x (simple (2*m+1) s (i.val+1))

def lowerCorrections (m s : Nat) (u : Window (2*m+1)) (terms : List (Window (2*m+1))) : Prop :=
  terms.Nodup ∧ ∀ z, z∈terms ↔ z≠u ∧ Bruhat z u ∧
    ∃ zs, RightSimple m s z zs ∧ zs≠z ∧ Bruhat zs z

/-- Coefficient [v^d] of v^gap P(v^-2), with zero outside its parity. -/
def normalizeCoeff (p : Nat → Nat) (gap d : Int) : Nat :=
  if 0≤gap-d ∧ (gap-d)%2=0 then p ((gap-d)/2).toNat else 0

def inDouble {n : Nat} (u c : Window n) := ∃ x y, c=left x (right u y)

/-- Coordinate realization on the affine window group. The generic
canonical-basis hypotheses are in OrdinaryCoordinates; the calibration
records the concrete finite Weyl subgroup, Bruhat order, size and longest
length. The actual KL polynomial normalization uses v^(len C - len w0)
P(w0,C;v^-2) as in §7A. -/
structure KLWindows (m : Nat) extends
    Parabolic.OrdinaryCoordinates (Window (2*m+1)) (Perm (2*m+1)) where
  order_eq : ∀ x y, bruhat x y ↔ Bruhat x y
  all_finite : ∀ x, x∈finite
  finite_size : finite.length=factorial (2*m+1)
  longest_eq : longest=finiteElement (Perm.reverse (2*m+1))
  left_eq : ∀ g w, toOrdinaryCoordinates.left g w=Windows.left g w
  right_eq : ∀ w g, toOrdinaryCoordinates.right w g=Windows.right w g
  index_eq : ∀ g, index g = finiteElement g
  length_eq : maxLength=m*(2*m+1)
  /-- General finite-parabolic double-coset maximum, for every window. -/
  double_maximum : ∀ u : Window (2*m+1), ∃ t, inDouble u t ∧ ∀ c, inDouble u c → Bruhat c t
  coxLength : Window (2*m+1) → Nat
  reduced_length : ∀ w, ∃ word, Reduced w word ∧ word.length=coxLength w
  polynomial : Window (2*m+1) → Window (2*m+1) → Nat → Nat
  normalization : ∀ x y d, Parabolic.coeff (standard y x) d =
    normalizeCoeff (polynomial x y) ((coxLength y:Int)-coxLength x) d
  /-- Initial condition and the usual ordinary KL recursion in normalized
  standard coordinates. These pin the polynomial to actual window Bruhat
  order and actual affine simple reflections, independently of any family. -/
  identity_column : ∀ x d, Parabolic.coeff (standard (finiteElement (Perm.one _)) x) d =
    (match (Classical.propDecidable (x=finiteElement (Perm.one _) ∧ d=0)) with
      | .isTrue _ => 1 | .isFalse _ => 0)
  recursion : ∀ s, s<2*m+1 → ∀ x xs y u : Window (2*m+1), RightSimple m s x xs →
    RightSimple m s y u → Bruhat u y → u≠y → ∃ terms, lowerCorrections m s u terms ∧
    ∀ d, Parabolic.coeff (standard y x) d +
      Parabolic.sumBy terms (fun z => Parabolic.coeff (standard u z) 1 * Parabolic.coeff (standard z x) d) =
      Parabolic.coeff (standard u xs) d +
      Parabolic.coeff (standard u x) (match Classical.propDecidable (Bruhat xs x) with
        | .isTrue _ => d+1 | .isFalse _ => d-1)

def Greatest (m : Nat) (top : Window (2*m+1)) :=
  inCoset m top ∧ ∀ w, inCoset m w → Bruhat w top

/-- Nelsen--Ram 3.17(d), with the degree doubled in the spherical
coordinate and the specific balanced translation λ=ρ−(e₁−e_N). -/
def NR_spherical (D : KLWindows m) (kostka : Nat → Nat) :=
  ∀ top, Greatest m top → ∀ j : Nat, Parabolic.coeff (D.standard top D.longest) (2*(j:Int)) = kostka j

/-- Lemma 7B.1, for every nonzero spherical coefficient A at degree j and
every right-maximal ordinary column. The integer inequality avoids division
and is equivalent to [v^d]h_c ≥ A/N!. -/
theorem spherical_to_ordinary (m : Nat) (hm : 2≤m) (D : KLWindows m) (kostka : Nat → Nat)
    (spherical : NR_spherical D kostka) (c : Window (2*m+1)) (hc : inCoset m c)
    (rightMax : ∀ g, Bruhat (right c g) c) (j : Nat) (positive : 0<kostka j) :
    ∃ d : Int, 1≤d ∧ d≤2*(j:Int)+(m*(2*m+1):Nat) ∧
      kostka j ≤ factorial (2*m+1) *
        normalizeCoeff (D.polynomial D.longest c) ((D.coxLength c:Int)-D.coxLength D.longest) d := by
  obtain ⟨top,member,greatest⟩ := D.double_maximum (translation m)
  have ht : Greatest m top := ⟨member,greatest⟩
  obtain ⟨x,y,hxy⟩ := same_coset hc ht.1
  have known := spherical top ht j
  have mid := Parabolic.ordinary_average D.toOrdinaryCoordinates
    (c:=c) (top:=top)
    (fun g _ => (D.order_eq _ _).mpr (by rw [D.right_eq]; exact rightMax g))
    (fun g _ => (D.order_eq _ _).mpr (by rw [D.left_eq]; exact ht.2 _ (closed_left ht.1 g)))
    ((D.order_eq _ _).mpr (ht.2 _ hc))
    (by rw [D.longest_eq]; exact nonfinite hm hc _)
    ⟨x,D.all_finite x,y,D.all_finite y,by rw [D.left_eq,D.right_eq]; exact hxy⟩
    positive (Nat.le_of_eq known.symm)
  simpa [D.normalization,D.length_eq,D.finite_size] using mid

/-- Coefficient of the ordinary KL polynomial in the normalization explicitly
stated in §7A. The double-coset maximum is supplied by the general finite
parabolic theorem and need not be provided for the chosen column. -/
theorem uniform_first_cutoff (m : Nat) (hm : 2≤m) (D : KLWindows m) (kostka : Nat → Nat)
    (charge : NR_charge_formula m kostka) (spherical : NR_spherical D kostka)
    (c : Window (2*m+1)) (hc : inCoset m c) (rightMax : ∀ g, Bruhat (right c g) c) :
    ∃ d : Int, 1≤d ∧ d≤2*(m*(m-1)+(m-2)^2 : Nat)+(m*(2*m+1):Nat) ∧
      2^triangular (m-3) ≤ factorial (2*m+1) *
        normalizeCoeff (D.polynomial D.longest c) ((D.coxLength c:Int)-D.coxLength D.longest) d := by
  have k := spherical_top_lower m hm kostka charge
  have pos : 0<kostka (m*(m-1)+(m-2)^2) := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) k
  obtain ⟨d,lo,hi,bound⟩ := spherical_to_ordinary m hm D kostka spherical c hc rightMax _ pos
  exact ⟨d,lo,hi,Nat.le_trans k bound⟩

private theorem factorial_bound (n : Nat) : factorial n ≤ n^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [factorial,Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_trans ih (Nat.pow_le_pow_left (by omega) _))

theorem factorial_bit_cost (n : Nat) : factorial n ≤ 2^(n*(n.log2+1)) := by
  by_cases z : n=0
  · subst n; simp [factorial]
  · have large : n≤2^(n.log2+1) := Nat.le_of_lt ((Nat.log2_lt z).mp (by omega))
    calc
      factorial n ≤ n^n := factorial_bound n
      _ ≤ (2^(n.log2+1))^n := Nat.pow_le_pow_left large n
      _ = 2^(n*(n.log2+1)) := by rw [←Nat.pow_mul,Nat.mul_comm]

/-- Explicit integral exponent with the factorial loss removed. In
particular the exponent is m²/2−O(m log m) with the paper’s cutoff. -/
theorem first_exponential_bound (m : Nat) (hm : 2≤m) (D : KLWindows m) (kostka : Nat → Nat)
    (charge : NR_charge_formula m kostka) (spherical : NR_spherical D kostka)
    (c : Window (2*m+1)) (hc : inCoset m c) (rightMax : ∀ g, Bruhat (right c g) c) :
    ∃ d : Int, 1≤d ∧ d≤2*(m*(m-1)+(m-2)^2 : Nat)+(m*(2*m+1):Nat) ∧
      2^(triangular (m-3)-(2*m+1)*((2*m+1).log2+1)) ≤
        normalizeCoeff (D.polynomial D.longest c) ((D.coxLength c:Int)-D.coxLength D.longest) d := by
  obtain ⟨d,lo,hi,ineq⟩ := uniform_first_cutoff m hm D kostka charge spherical c hc rightMax
  refine ⟨d,lo,hi,?_⟩
  let N := 2*m+1
  let bits := triangular (m-3)
  let lost := N*(N.log2+1)
  let q := normalizeCoeff (D.polynomial D.longest c) ((D.coxLength c:Int)-D.coxLength D.longest) d
  have h : 2^bits ≤ 2^lost*q := Nat.le_trans ineq (Nat.mul_le_mul_right q (factorial_bit_cost N))
  change 2^(bits-lost)≤q
  by_cases tiny : bits≤lost
  · rw [Nat.sub_eq_zero_of_le tiny,Nat.pow_zero]
    by_cases z : q=0
    · simp [z] at h
    · omega
  · have e : bits=lost+(bits-lost) := by omega
    have split : 2^bits=2^lost*2^(bits-lost) := by
      calc 2^bits = 2^(lost+(bits-lost)) := congrArg (2^·) e
           _ = _ := Nat.pow_add _ _ _
    rw [split] at h
    exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos (by decide))

end MuThree.Affine.Windows
