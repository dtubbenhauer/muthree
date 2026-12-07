import MuThree.OrdinaryMixedCut
import MuThree.TripodReduction
import WebMu.Revised.Algebra

/-! The physical mixed closure of the marked ordinary axial chains, including
both short endpoints. At each of the nine actual charts the two skein
branches reduce to the same oriented tripod at the three outgoing ports.
The cut and local relations below apply to arbitrary planar exteriors. -/
namespace MuThree.OrdinaryMixed
open StripAxial (Chart chartAt)
open Double.Diagram TripodReduction Prisms WebMu WebMu.Laurent WebMu.Revised.Algebra
open StripSix (options all_options)

abbrev Panel := Nat×Graph
def panel (c:Chart) : Panel := ((frame c).east,(frame c).graph)
def tailPanels (b:Bool) : List Bool→List Panel
  | []=>[panel ⟨some b,none⟩]
  | a::ms=>panel ⟨some b,some a⟩::tailPanels a ms
def panels : List Bool→List Panel
  | []=>[panel ⟨none,none⟩]
  | b::ms=>panel ⟨none,some b⟩::tailPanels b ms

private theorem tail_size (b:Bool) (ms:List Bool) : (tailPanels b ms).length=ms.length+1 := by
  induction ms generalizing b with
  | nil=>rfl
  | cons a ms ih=>simp [tailPanels,ih]

private theorem panel_count (ms:List Bool) : (panels ms).length=ms.length+1 := by
  cases ms with
  | nil=>rfl
  | cons b ms=>simp [panels,tail_size]

private theorem tail_get (b:Bool) (ms:List Bool) (i:Nat) (hi:i≤ms.length) :
    (tailPanels b ms)[i]?=some (panel ⟨(b::ms)[i]?,ms[i]?⟩) := by
  induction i generalizing b ms with
  | zero=>cases ms <;> rfl
  | succ i ih=>
    cases ms with
    | nil=>simp at hi
    | cons a ms=>exact ih a ms (by simpa using hi)

private theorem panel_get (ms:List Bool) (i:Nat) (hi:i≤ms.length) :
    (panels ms)[i]?=some (panel (chartAt ms i)) := by
  cases ms with
  | nil=>
    have z:i=0:=by simpa using hi
    subst i;rfl
  | cons b ms=>
    cases i with
    | zero=>rfl
    | succ i=>
      have h:=tail_get b ms i (by simpa using hi)
      simpa only [panels,List.getElem?_cons_succ,chartAt,Nat.succ_ne_zero,if_false,Nat.succ_sub_one] using h

theorem exact_panels (ms:List Bool) :
    (slabs ms).map (fun s=>(s.east,s.graph))=panels ms := by
  apply List.ext_getElem?
  intro i
  by_cases hi:i≤ms.length
  · rw [panel_get ms i hi]
    simp only [slabs,List.getElem?_map,List.getElem?_range (by omega : i<ms.length+1),Option.map_some];rfl
  · have sz:(slabs ms).length=ms.length+1:=by simp [slabs]
    rw [List.getElem?_eq_none (by simp only [List.length_map,sz];omega),List.getElem?_eq_none (by rw [panel_count];omega)]


def p6 := mul Prisms.three (add (pow Prisms.two 4) (add (pow Prisms.two 2) (pow Prisms.two 2)))
def q := normalizedPrism 0

def factor (c:Chart) := match c.west,c.east with
  | none,none => mul (pow Prisms.two 6) p6
  | none,some _ => mul (pow Prisms.two 4) q
  | some _,some _ => mul (pow Prisms.two 3) q
  | some _,none => mul (pow Prisms.two 5) p6

def firstGraph (c:Chart) := if c.west.isNone then (frame c).graph else capWest tripA (frame c)

set_option maxRecDepth 100000 in
private theorem finite_factors : options.all (fun w=>options.all (fun e=>
    decide (reduce (frame ⟨w,e⟩).east tripA (firstGraph ⟨w,e⟩)=some (factor ⟨w,e⟩))))=true := by native_decide

theorem prism_reduction (c:Chart) : Derive (frame c).east tripA (firstGraph c) (factor c) := by
  obtain ⟨w,e⟩:=c
  exact reduce_sound (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp finite_factors w (all_options _)) e (all_options _)))

set_option maxRecDepth 50000 in
private theorem validCharts : options.all (fun w=>options.all (fun e=>
    let f:=frame ⟨w,e⟩; valid f.bound f.graph))=true := by native_decide

theorem chart_valid (c:Chart) : valid (frame c).bound (frame c).graph=true :=
  List.all_eq_true.mp (List.all_eq_true.mp validCharts c.west (all_options _)) c.east (all_options _)

structure Laws where
  closed {D : Type} : (D→D)→(D→D)→Poly
  value : List Panel→Poly
  cut {D L : Type} {edge cycle:D→D} {label:D→L} {ss} : RibbonSlicing.Cut edge cycle label ss →
    closed edge cycle=value (ss.map (fun s=>(s.east,s.graph)))
  reduce {b t g p} (tail:List Panel) : Derive b t g p →
    value ((b,g)::tail)=ofList p*value ((b,form b t)::tail)
  tripod {t : Graph} (f : StripAxial.Frame) (tail : List Panel) : (t=tripA ∨ t=tripB) →
    f.west=3 → valid f.bound f.graph=true →
    value ((3,t)::(f.east,f.graph)::tail)=value ((f.east,capWest t f)::tail)
  empty : value [(0,#[])]=1

private theorem right_end (F:Laws) (b:Bool) :
    F.value ((3,tripA)::[panel ⟨some b,none⟩])=ofList (factor ⟨some b,none⟩) := by
  let c:Chart:=⟨some b,none⟩
  have wh:(frame c).west=3:=(actual _).2.1
  have eh:(frame c).east=0:=(actual _).2.2.1
  change F.value ((3,tripA)::[((frame c).east,(frame c).graph)])=_
  rw [F.tripod _ _ (Or.inl rfl) wh (chart_valid c)]
  change F.value [((frame c).east,firstGraph c)]=_
  rw [F.reduce _ (prism_reduction c),eh];simp [form,F.empty,c]

private def power (v:Poly) : Nat→Poly | 0=>1 | n+1=>v*power v n
private theorem of_pow (v:Laurent) (n:Nat) : ofList (pow v n)=power (ofList v) n := by
  induction n with | zero=>rfl | succ n ih=>exact congrArg (ofList v * ·) ih

private theorem power_add (v:Poly) (m n:Nat) : power v (m+n)=power v m*power v n := by
  induction m with
  | zero=>simp [power]
  | succ m ih=>simp [Nat.succ_add,power,ih,poly_mul_assoc]

private theorem commute_middle (a b c d : Poly) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [poly_mul_assoc,←poly_mul_assoc b c,poly_mul_comm b c,poly_mul_assoc,←poly_mul_assoc]

private theorem tail_value (F:Laws) (b:Bool) (ms:List Bool) :
    F.value ((3,tripA)::tailPanels b ms)=
      (power (ofList Prisms.two) (3*ms.length+5))*(power (ofList q) ms.length*ofList p6) := by
  induction ms generalizing b with
  | nil=>simpa [tailPanels,factor,of_pow,power,ofList_mul] using right_end F b
  | cons a ms ih=>
    let c:Chart:=⟨some b,some a⟩
    have wh:(frame c).west=3:=(actual _).2.1
    have eh:(frame c).east=3:=(actual _).2.2.1
    change F.value ((3,tripA)::((frame c).east,(frame c).graph)::tailPanels a ms)=_
    rw [F.tripod _ _ (Or.inl rfl) wh (chart_valid c)]
    change F.value (((frame c).east,firstGraph c)::tailPanels a ms)=_
    rw [F.reduce _ (prism_reduction c),eh]
    change ofList (mul (pow Prisms.two 3) q)*F.value ((3,tripA)::tailPanels a ms)=_
    rw [ih,ofList_mul,of_pow,commute_middle,←power_add]
    rw [show 3+ (3*ms.length+5)=3*(a::ms).length+5 by simp;omega]
    rw [←poly_mul_assoc (ofList q)]
    rfl

/-- The full Laurent polynomial in Lemma 3C.1, for n = ms.length+1. -/
def formula (ms:List Bool) := mul (pow Prisms.two (3*(ms.length+1)+3)) (mul (pow q ms.length) p6)

theorem physical_polynomial (F:Laws) (ms:List Bool) :
    F.closed (@partner ms) (@turn ms)=ofList (formula ms) := by
  rw [F.cut (physical_cut ms),exact_panels]
  cases ms with
  | nil=>
    let c:Chart:=⟨none,none⟩
    change F.value [((frame c).east,firstGraph c)]=_
    rw [F.reduce _ (prism_reduction c),(actual c).2.2.1]
    change ofList (factor c)*F.value [(0,#[])]=_
    rw [F.empty,poly_mul_one];apply congrArg ofList; native_decide
  | cons a ms=>
    let c:Chart:=⟨none,some a⟩
    change F.value (((frame c).east,firstGraph c)::tailPanels a ms)=_
    rw [F.reduce _ (prism_reduction c),(actual c).2.2.1]
    change ofList (mul (pow Prisms.two 4) q)*F.value ((3,tripA)::tailPanels a ms)=_
    rw [tail_value,ofList_mul,of_pow,commute_middle,←power_add,←poly_mul_assoc (ofList q)]
    simp only [formula,ofList_mul,of_pow,List.length_cons]
    rw [show 4+(3*ms.length+5)=3*(ms.length+1+1)+3 by omega];rfl

theorem formula_monic (ms:List Bool) : Monic (formula ms) (6*((ms.length: Int)+1)+6) := by
  have peq:p6=mul (mul Prisms.two Prisms.three) q:=by native_decide
  have prism:Monic p6 6:=peq ▸ monic_mul (monic_mul two_top three_top) (prism_factor 0)
  have qmonic:Monic q 3:=prism_factor 0
  have all n : Monic (pow q n) (3*(n:Int)) := by
    induction n with
    | zero=>simp [pow,one,monomial,Monic,Bounded,coeff]
    | succ n ih=>exact (show 3+3*(n:Int)=3*((n+1:Nat):Int) by omega) ▸ monic_mul qmonic ih
  have h:=monic_mul (two_power (3*(ms.length+1)+3)) (monic_mul (all ms.length) prism)
  exact (show ((3*(ms.length+1)+3:Nat):Int)+(3*(ms.length:Int)+6)=6*((ms.length:Int)+1)+6 by omega) ▸ h

theorem physical_top (F:Laws) (ms:List Bool) :
    let p:= F.closed (@partner ms) (@turn ms)
    coefficient p (6*((ms.length:Int)+1)+6)=1 ∧ ∀d,6*((ms.length:Int)+1)+6<d → coefficient p d=0 := by
  rw [physical_polynomial];exact ⟨(formula_monic ms).2,fun d above=>zero_above _ (formula_monic ms).1 above⟩

end MuThree.OrdinaryMixed
