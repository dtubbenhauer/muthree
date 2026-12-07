import Std

/-! Integral universal construction in a fixed degree (§2B).
A sum of dotted prefoams represents the same vector as another sum if
every complementary test foam gives the same closed integral evaluation.
Bending works before quotienting. Only bijections of generators and
tests preserving the closed evaluation are required. -/
namespace MuThree.MixedHom

structure Presentation where
  Gen : Type
  Test : Type
  closedValue : Gen → Test → Int

abbrev Chains (P : Presentation) := List (Int × P.Gen)

def pair (P : Presentation) (x : Chains P) (t : P.Test) : Int :=
  (x.map fun (c,g) => c * P.closedValue g t).sum

def radical (P : Presentation) : Setoid (Chains P) where
  r x y := ∀ t, pair P x t = pair P y t
  iseqv := ⟨fun _ _ => rfl,fun h t => (h t).symm,fun h k t => (h t).trans (k t)⟩

abbrev State (P : Presentation) := Quotient (radical P)

private theorem pair_append (P : Presentation) (x y : Chains P) (t : P.Test) :
    pair P (x++y) t = pair P x t + pair P y t := by
  induction x with
  | nil => simp [pair]
  | cons a x ih =>
    change a.1 * P.closedValue a.2 t + pair P (x++y) t =
      (a.1 * P.closedValue a.2 t + pair P x t) + pair P y t
    rw [ih,Int.add_assoc]

def plus (P : Presentation) : State P → State P → State P :=
  Quotient.lift₂ (fun x u => Quotient.mk (radical P) (x ++ u)) (by
    intro x u y v hx hu
    apply Quotient.sound
    intro t
    rw [pair_append,pair_append,hx t,hu t])

def dilate (z : Int) (x : Chains P) : Chains P := x.map fun (c,g) => (z*c,g)

theorem pair_dilate (P : Presentation) (z : Int) (x : Chains P) (t : P.Test) :
    pair P (dilate z x) t = z * pair P x t := by
  induction x with
  | nil => simp [pair,dilate]
  | cons a x ih =>
    change (z*a.1)*P.closedValue a.2 t + pair P (dilate z x) t =
      z*(a.1*P.closedValue a.2 t + pair P x t)
    rw [ih,Int.mul_add,Int.mul_assoc]

def scale (P : Presentation) (z : Int) : State P → State P :=
  Quotient.lift (fun x => Quotient.mk (radical P) (dilate z x)) (by
    intro x y h
    apply Quotient.sound
    intro t
    rw [pair_dilate,pair_dilate,h t])

structure Bending (P Q : Presentation) where
  bend : P.Gen → Q.Gen
  unbend : Q.Gen → P.Gen
  undo : ∀ a, unbend (bend a)=a
  redo : ∀ b, bend (unbend b)=b
  moveTest : Q.Test → P.Test
  backTest : P.Test → Q.Test
  tests : ∀ t, moveTest (backTest t)=t
  value : ∀ a t, Q.closedValue (bend a) t = P.closedValue a (moveTest t)

def transport (f : P.Gen → Q.Gen) (x : Chains P) : Chains Q :=
  x.map fun (c,g) => (c,f g)

private theorem transport_value (b : Bending P Q) (x : Chains P) (t : Q.Test) :
    pair Q (transport b.bend x) t = pair P x (b.moveTest t) := by
  simp [pair,transport,List.map_map,Function.comp_def,b.value]

private theorem back_value (b : Bending P Q) (x : Chains Q) (t : P.Test) :
    pair P (transport b.unbend x) t = pair Q x (b.backTest t) := by
  have ev (a : Q.Gen) : P.closedValue (b.unbend a) t = Q.closedValue a (b.backTest t) := by
    simpa [b.redo,b.tests] using (b.value (b.unbend a) (b.backTest t)).symm
  simp [pair,transport,List.map_map,Function.comp_def,ev]

def forward (b : Bending P Q) : State P → State Q :=
  Quotient.lift (fun x => Quotient.mk (radical Q) (transport b.bend x)) (by
    intro x y h
    apply Quotient.sound
    intro t
    rw [transport_value,transport_value,h])

def backward (b : Bending P Q) : State Q → State P :=
  Quotient.lift (fun x => Quotient.mk (radical P) (transport b.unbend x)) (by
    intro x y h
    apply Quotient.sound
    intro t
    rw [back_value,back_value,h])

theorem backward_forward (b : Bending P Q) (x : State P) : backward b (forward b x)=x := by
  induction x using Quotient.inductionOn with
  | _ v =>
    apply Quotient.sound
    intro t
    rw [back_value,transport_value,b.tests]

theorem forward_backward (b : Bending P Q) (x : State Q) : forward b (backward b x)=x := by
  induction x using Quotient.inductionOn with
  | _ v =>
    apply congrArg (Quotient.mk (radical Q))
    simp [transport,List.map_map,Function.comp_def,b.redo]

theorem forward_plus (b : Bending P Q) (x y : State P) :
    forward b (plus P x y)=plus Q (forward b x) (forward b y) := by
  induction x using Quotient.inductionOn with
  | _ a =>
    induction y using Quotient.inductionOn with
    | _ c =>
      apply congrArg (Quotient.mk (radical Q))
      exact List.map_append

theorem forward_scale (b : Bending P Q) (z : Int) (x : State P) :
    forward b (scale P z x)=scale Q z (forward b x) := by
  induction x using Quotient.inductionOn with
  | _ a =>
    apply congrArg (Quotient.mk (radical Q))
    simp [transport,dilate,List.map_map,Function.comp_def]

structure Basis (P : Presentation) (rank : Nat) where
  coord : State P → (Fin rank → Int)
  vector : (Fin rank → Int) → State P
  recover : ∀ x, vector (coord x) = x
  coordinates : ∀ v, coord (vector v) = v
  add : ∀ x y i, coord (plus P x y) i = coord x i + coord y i
  scalar : ∀ z x i, coord (scale P z x) i = z * coord x i

def pullBasis (b : Bending P Q) (B : Basis Q r) : Basis P r where
  coord x := B.coord (forward b x)
  vector v := backward b (B.vector v)
  recover x := by rw [B.recover,backward_forward]
  coordinates v := by rw [forward_backward,B.coordinates]
  add x y i := by rw [forward_plus,B.add]
  scalar z x i := by rw [forward_scale,B.scalar]

/-- The elementary shift in Lemma 2B.1, in both orders of the boundary.
The reflection invariance and Laurent symmetry can be checked coefficientwise. -/
theorem lowest_terms (b : Nat) (p q : Int → Nat) (reflect : ∀ d, q d = p d)
    (symm : ∀ d, p (-d)=p d) (top : p b=1) (above : ∀ d, (b:Int)<d → p d=0) :
    p (0-b)=1 ∧ q (0-b)=1 ∧ ∀ k : Int, k<0 → p (k-b)=0 ∧ q (k-b)=0 := by
  have htop : p (0-b)=1 := by simpa using (symm b).trans top
  refine ⟨htop,(reflect _).trans htop,?_⟩
  intro k hk
  have h := above (-(k-b)) (by omega)
  have hz := (symm (k-b)).symm.trans h
  exact ⟨hz,(reflect _).trans hz⟩

end MuThree.MixedHom
