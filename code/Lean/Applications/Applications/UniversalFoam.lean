import MuThree.BinaryGeometryIntegerPairings
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic

/-! Universal prefoams can be specialized throughout a movie. An ordinary
homogeneous foam has a unique lift only in a degree where the graded-free
basis has no lower shifts. These are separate operations. -/
noncomputable section
namespace MuThree.Application.UniversalFoam
open MuThree.Pigments MuThree.FoamTrace MuThree.MixedHom
open MuThree.BinaryGeometry.FoamMovie MuThree.BinaryGeometry.Pairing

abbrev Exponent := Fin 3 →₀ ℕ
abbrev Parameters := MvPolynomial (Fin 3) ℤ
abbrev Key (r : ℤ→ℕ) := (d : ℤ) × Fin (r d)
abbrev Vector (r : ℤ→ℕ) := Key r →₀ Parameters

def weight (m : Exponent) : ℕ := 2*m 0+4*m 1+6*m 2
theorem weight_zero (m : Exponent) : weight m=0 ↔ m=0 := by
  constructor
  · intro h
    unfold weight at h
    ext j
    have a : m 0=0 := by omega
    have b : m 1=0 := by omega
    have c : m 2=0 := by omega
    fin_cases j <;> first | exact a | exact b | exact c
  · rintro rfl;rfl

private theorem cast_const (c : ℤ) : (c:Parameters)=MvPolynomial.C c := by
  simpa only [Int.cast_id] using (map_intCast (MvPolynomial.C : ℤ →+* Parameters) c).symm

def Homogeneous {r : ℤ→ℕ} (x : Vector r) (d : ℤ) := ∀ (k : Key r) (m : Exponent),
  k.1+(weight m:ℤ)≠d → MvPolynomial.coeff m (x k)=0

def constantAt {r : ℤ→ℕ} (x : Vector r) (j : Fin (r 0)) := MvPolynomial.coeff 0 (x ⟨0,j⟩)

def originVector {r : ℤ→ℕ} (j : Fin (r 0)) : Vector r := Finsupp.single ⟨0,j⟩ 1

/-- Coefficients of every homogeneous degree-zero polynomial vector reduce to
integer constants, because the parameters have degrees 2,4,6 and the basis
has no negative shift. With one degree-zero generator it is an integer multiple
of the corresponding universal generator. -/
theorem degree_zero {r : ℤ→ℕ} (neg : ∀d<0,r d=0) (one : r 0=1) (x : Vector r)
    (hom : Homogeneous x 0) (j : Fin (r 0)) :
    x=constantAt x j • originVector j := by
  classical
  ext k m
  by_cases eq : k=⟨0,j⟩
  · subst k
    by_cases e : m=0
    · subst m
      simp [originVector,constantAt]
      rw [cast_const,MvPolynomial.coeff_C];simp
    · have ht : weight m≠0 := fun h=>e ((weight_zero m).mp h)
      have van := hom ⟨0,j⟩ m (by simp [ht])
      simp [originVector,van]
      rw [cast_const,MvPolynomial.coeff_C];simp [Ne.symm e]
  · have pos : 0<k.1 := by
      rcases k with ⟨d,i⟩
      change 0<d
      have low : ¬d<0 := by intro bad; have h := neg d bad; have := i.isLt;omega
      by_contra nn
      have z : d=0 := by omega
      subst d
      have ij : i=j := Fin.ext (by have := i.isLt;have := j.isLt;omega)
      exact eq (by rw [ij])
    have van := hom k m (by omega)
    simp [originVector,Ne.symm eq,van,Finsupp.single_eq_of_ne]

/-- Each stage contains universal foam diagrams. Appending one local
reflected elementary movie is compatible with pigment specialization;
the grading is computed by summing the elementary degrees. -/
structure Movie {C : ColoredCategory} {S G} {lab : S→Local} {ok : G→S→Prop} {next}
    (L : LocalLaws C S G lab ok next) (initial : G) (delta : S→ℤ) where
  Draw : G→Type
  start : Draw initial
  append (g s) : ok g s → Draw g → Draw (next g s)
  degree (g) : Draw g → ℤ
  start_zero : degree initial start=0
  graded (g s) (h : ok g s) (v : Draw g) : degree _ (append g s h v)=degree g v+delta s
  color (g) : Draw g → C.Hom (L.object g) (L.object initial)
  cylinder : color initial start=C.ident _
  localColor (g s) (h : ok g s) (v : Draw g) :
    color _ (append g s h v)=C.comp (color g v) (L.up g s h)

variable {C : ColoredCategory} {S G} {lab : S→Local} {ok : G→S→Prop} {next initial delta}
  {L : LocalLaws C S G lab ok next} (M : Movie L initial delta)
  {g f : G}

def stack {g f : G} (xs : List S) (path : Path ok next g xs f) (v : M.Draw g) : M.Draw f :=
  match xs with
  | [] => empty_path path ▸ v
  | s::ss => stack ss (split_path path).2 (M.append g s (split_path path).1 v)

theorem grade_stack (xs : List S) (path : Path ok next g xs f) (v : M.Draw g) :
    M.degree f (stack M xs path v)=M.degree g v+(xs.map delta).sum := by
  induction xs generalizing g with
  | nil => have e := empty_path path;cases e;simp [stack]
  | cons s ss ih =>
    rw [stack,ih,M.graded]
    simp [add_assoc]

theorem color_stack (xs : List S) (path : Path ok next g xs f) (v : M.Draw g)
    (r : Reduction C (L.object initial) (L.object g)) (h : M.color g v=inclusion r) :
    M.color f (stack M xs path v)=inclusion (extend L xs path r) := by
  induction xs generalizing g with
  | nil => have e := empty_path path;cases e;exact h
  | cons s ss ih =>
    rw [stack,extend];apply ih;rw [M.localColor,h];rfl

/-- The graded-free universal basis and its two scalar specializations.
Coordinates at the ordinary origin and at the colored roots are independent
base changes of the same free module. Neither specialization factors through
the other on arbitrary (possibly negative-degree) intermediate spaces. -/
structure Terminal (f : G) (r : ℤ→ℕ) (P : Presentation) where
  coords : M.Draw f → Vector r
  graded (v) : Homogeneous (coords v) (M.degree f v)
  ordinary : M.Draw f → State P
  ordinaryBasis : MixedHom.Basis P (r 0)
  origin (v) (grade : M.degree f v=0) (j) : ordinaryBasis.coord (ordinary v) j=constantAt (coords v) j
  colored : Vector r → C.Hom (L.object f) (L.object initial)
  scalar (a : ℤ) (v : Vector r) : colored (a • v)=C.act (a,0) (colored v)
  atRoots (v) : M.color f v=colored (coords v)

theorem terminal_index {r : ℤ→ℕ} {P : Presentation} (T : Terminal M f r P)
    (noNeg : ∀d<0,r d=0) (rankOne : r 0=1)
    (xs : List S) (path : Path ok next initial xs f) (sum : (xs.map delta).sum=0)
    (trace : C.Hom (L.object f) (L.object f)→E)
    (linear : ∀a v, trace (C.act a v)=times a (trace v)) (close : unit (trace (C.ident _))) :
    let x := stack M xs path M.start
    (T.ordinaryBasis.coord (T.ordinary x) ⟨0,by omega⟩).natAbs=1 := by
  let x := stack M xs path M.start
  let j : Fin (r 0) := ⟨0,by omega⟩
  let a := T.ordinaryBasis.coord (T.ordinary x) j
  let R := extend L xs path (.stop _)
  have eqn : M.color f x=inclusion R := color_stack M xs path M.start (.stop _) M.cylinder
  have gz : M.degree f x=0 := by rw [show M.degree f x=_ from grade_stack M xs path M.start,M.start_zero,sum,add_zero]
  have homogen := T.graded x
  rw [gz] at homogen
  have coordinates : T.coords x=a • originVector j := by
    rw [show a=constantAt (T.coords x) j from T.origin x gz j]
    exact degree_zero noNeg rankOne _ homogen _
  apply inclusion_primitive R trace linear close a
  refine ⟨trace (C.comp (projection R) (T.colored (originVector j))),?_⟩
  rw [←eqn,T.atRoots,coordinates,T.scalar,C.scale_right,linear]
  simp [times,Pigments.scale]

end MuThree.Application.UniversalFoam
