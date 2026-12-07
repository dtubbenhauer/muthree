import MuThree.OrdinaryOrientation
import MuThree.RedCount

/-! Manuscript Lemma 2C.3. The degree statement follows from the numbers
of elementary zips and caps in Robert's construction, as in his proof
of Lemma 3.18 (p. 1324). The signed contributions to evaluations are the
published resolution of Lemmas 3.20–3.23. The argument allows more than
two gray half-edges on a selected face. -/
namespace MuThree.RedGrading
open MixedHom

structure Graph where
  v : Nat
  e : Nat
  ends : Fin e → Fin v × Fin v
  half : Fin v → Nat

def tips (G : Graph) := ((List.finRange G.e).map (fun j => (G.ends j).1.val)) ++
  ((List.finRange G.e).map (fun j => (G.ends j).2.val))
def sources (G : Graph) (o : Fin G.e → Bool) := (List.finRange G.e).map fun j =>
  if o j then (G.ends j).1.val else (G.ends j).2.val
def degree (G : Graph) (i : Fin G.v) := (tips G).count i.val
def out (G : Graph) (o : Fin G.e → Bool) (i : Fin G.v) := (sources G o).count i.val
def grayPairs (G : Graph) (i : Fin G.v) := G.half i-degree G i
def level (G : Graph) (o : Fin G.e → Bool) (i : Fin G.v) : Int := 2-(G.half i:Int)+out G o i
def fitting (G : Graph) (o : Fin G.e → Bool) := (List.finRange G.v).all fun i => decide (0≤level G o i)
def total (G : Graph) (o : Fin G.e → Bool) := ((List.finRange G.v).map (level G o)).sum
def Exact (G : Graph) := ∃o, fitting G o=true ∧ total G o=0

private theorem sum_level (G : Graph) (o) (xs : List (Fin G.v)) :
    (xs.map (level G o)).sum=2*(xs.length:Int)-((xs.map G.half).sum:Int)+((xs.map (out G o)).sum:Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add] at *; rw [ih]; unfold level; omega

private theorem sum_out (G : Graph) (o) : ((List.finRange G.v).map (out G o)).sum=G.e := by
  have h (x : Nat) (hx : x∈sources G o) : x<G.v := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    split <;> exact Fin.isLt _
  simpa [out,sources] using OrdinaryPlanar.sum_counts (sources G o) G.v h

private theorem sum_degree (G : Graph) : ((List.finRange G.v).map (degree G)).sum=2*G.e := by
  have h (x : Nat) (hx : x∈tips G) : x<G.v := by
    rcases List.mem_append.mp hx with h|h <;> obtain ⟨j,_,rfl⟩ := List.mem_map.mp h <;> exact Fin.isLt _
  calc ((List.finRange G.v).map (degree G)).sum = (tips G).length := OrdinaryPlanar.sum_counts (tips G) G.v h
       _ = _ := by simp [tips,Nat.two_mul]

theorem total_independent (G:Graph) (a b:Fin G.e→Bool) : total G a=total G b := by
  unfold total;rw [sum_level,sum_level,sum_out,sum_out]

theorem fitting_iff_zero (G:Graph) (ex:Exact G) (o:Fin G.e→Bool) :
    fitting G o=true ↔ ∀i,level G o i=0 := by
  obtain ⟨other,_,zero⟩:=ex
  have totalZero:total G o=0:=(total_independent _ _ _).trans zero
  have every (i:Fin G.v) : i∈List.finRange G.v:=List.mem_ofFn.mpr ⟨i,rfl⟩
  constructor
  · intro fits
    have pos (x:Fin G.v) : 0≤level G o x:=of_decide_eq_true (List.all_eq_true.mp fits x (every _))
    have nonneg (xs:List (Fin G.v)) : 0≤(xs.map (level G o)).sum:=by
      induction xs with | nil=>simp | cons x xs ih=>simp only [List.map_cons,List.sum_cons];have :=pos x;omega
    have van (xs:List (Fin G.v)) (z:(xs.map (level G o)).sum=0) : ∀i∈xs,level G o i=0:=by
      induction xs with
      | nil=>simp
      | cons x xs ih=>
        have p:=pos x;have q:=nonneg xs
        simp only [List.map_cons,List.sum_cons] at z
        intro i hi;rcases List.mem_cons.mp hi with rfl|tail
        · omega
        · exact ih (by omega) _ tail
    exact fun i=>van _ totalZero _ (every _)
  · intro all;apply List.all_eq_true.mpr;intro i _;simp [all i]

theorem degree_adjustment (G : Graph) (paired : ∀i,degree G i≤G.half i) (exact : Exact G) :
    -2*(G.v:Int)+G.e+(((List.finRange G.v).map (grayPairs G)).sum:Int)=0 := by
  have sum (xs : List (Fin G.v)) :
      (xs.map (grayPairs G)).sum+(xs.map (degree G)).sum=(xs.map G.half).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,grayPairs] at *; have := paired x; omega
  obtain ⟨o,_,hz⟩ := exact
  have lev := sum_level G o (List.finRange G.v)
  change ((List.finRange G.v).map (level G o)).sum=0 at hz
  rw [hz,List.length_finRange,sum_out] at lev
  have gr := sum (List.finRange G.v)
  rw [sum_degree] at gr
  omega

structure FoamCalculation (G : Graph) where
  state : Presentation
  composite : State state
  cylinder : State state
  reductionDegree : Int
  reflectedDegree : Int
  elementary : reductionDegree= -2*(G.v:Int)+G.e+(((List.finRange G.v).map (grayPairs G)).sum:Int)
  reflection : reflectedDegree=reductionDegree
  negative : Bool
  term : state.Test → (Fin G.e → Bool) → Int
  resolve (t : state.Test) : rationalize (evaluate state t composite)=rationalize ((Affine.bitWords G.e).map (term t)).sum
  localTerm (t : state.Test) (o : Fin G.e → Bool) : term t o=if fitting G o then
    (if negative then -1 else 1)*evaluate state t cylinder else 0

theorem paired_red_count (G : Graph) (paired : ∀i,degree G i≤G.half i) (exact : Exact G)
    (F : FoamCalculation G) :
    F.reductionDegree=0 ∧ F.reflectedDegree=0 ∧
    F.composite=scale F.state ((if F.negative then -1 else 1)*(((Affine.bitWords G.e).filter (fitting G)).length:Int)) F.cylinder := by
  have h := F.elementary.trans (degree_adjustment G paired exact)
  refine ⟨h,F.reflection.trans h,integral_red_count _ _ _ _ _ _ ?_⟩
  intro t
  simpa only [show F.term t = _ from funext (F.localTerm t)] using F.resolve t

end MuThree.RedGrading
