import MuThree.BinaryDoubleCut
import MuThree.RibbonEvaluation
import MuThree.BinaryGeometryIntegerPairings
import MuThree.SmallWebDoubles

/-! Appendix CD.1 on the *physical* doubled binary web. The four local
ribbon bijections are assembled in the scheduled order. The cap and all
69 state/letter or terminal evaluations are derived before applying
linearity in the remaining arbitrary exterior. -/
namespace MuThree.BinaryGeometry.DoubleDegree
open BinaryRail Cells Schedule FragmentStars FragmentGraphs DoubleSeams DoubleCut Doubled
open MuThree.Double MuThree.Double.Diagram MuThree.Double.Fragments MuThree.RibbonEvaluation MuThree.RibbonSlicing

private def letter : Move→Graph | .A => pieceA | .D => pieceD
private def tail (w : List Move) : List Panel := w.map (fun m=>(8,letter m))++[(0,capR)]

theorem relabel_all (w : List Move) : SamePieces ((slabs w).map panel) ((8,capL)::tail w) 0 := by
  let p:=ofWord w
  have middle (ts : List Tag) : SamePieces
      (((ts.map Piece.move++[Piece.right]).map (slab p)).map panel) (tail (ts.map Tag.move)) 8 := by
    induction ts with
    | nil => exact ⟨rfl,⟨dartIso .right⟩,trivial⟩
    | cons t ts ih => cases t with
      | A => exact ⟨rfl,⟨dartIso .A⟩,ih⟩
      | D => exact ⟨rfl,⟨dartIso .D⟩,ih⟩
  have mid:=middle (phases w)
  rw [phase_moves] at mid
  exact ⟨rfl,⟨dartIso .left⟩,mid⟩

private theorem leftProof : ∃ t, Derivation 8 capL t ∧ rowOf t=capTerms := by
  have v:=recovered left_reduction
  cases h : bracket 8 capL with
  | none => rw [h] at v;contradiction
  | some t => exact ⟨t,bracket_derivation h,by simp [capTerms,h]⟩

private theorem rightProof (s : State) : ∃ t, JoinProof s capR 0 t ∧ rowOf t=rightTerms s := by
  have v:=recovered (right_reductions s)
  cases h : plugBracket s capR 0 with
  | none => rw [h] at v;contradiction
  | some t => exact ⟨t,joinProof_of_success h,by simp [rightTerms,h]⟩

private theorem letterProof (m : Move) (s : State) : ∃ t, JoinProof s (letter m) 8 t ∧ rowOf t=transition m s := by
  have v : (plugBracket s (letter m) 8).map rowOf=some (matrix m s) := by
    cases m with | A => exact recovered (a_reductions s) | D => exact recovered (d_reductions s)
  cases h : plugBracket s (letter m) 8 with
  | none => rw [h] at v;contradiction
  | some t =>
    refine ⟨t,joinProof_of_success h,?_⟩
    rw [transition_terms,←Option.some.inj (by simpa [h] using v : some (rowOf t)=some (matrix m s))] 

private theorem suffix_value (K : Laws) (w : List Move) (s : State) :
    K.evaluate ((8,basisGraph 8 s)::tail w)=fragmentSuffix w s := by
  induction w generalizing s with
  | nil =>
    obtain ⟨t,pr,r⟩:=rightProof s
    have val:=K.join [] pr
    rw [r] at val
    simpa only [tail,List.map_nil,List.nil_append,fragmentSuffix,basisGraph,ite_true,K.empty] using val
  | cons m w ih =>
    obtain ⟨t,pr,r⟩:=letterProof m s
    have val:=K.join (tail w) pr
    rw [r] at val
    change K.evaluate ((8,basisGraph 8 s)::(8,letter m)::tail w)=_
    rw [val];exact congrArg (contract (transition m s)) (funext ih)

/-- Coefficient equality at *every* Laurent degree, including below the
top, after cutting the geometric double along all its actual ports. -/
theorem physical_coefficients (K : Laws) (w : List Move) : let p:=ofWord w
    K.closed (partner p) (turnSheet p)=fragmentCoefficient w := by
  dsimp only
  rw [K.cut (physical_cut w),K.relabel (relabel_all w)]
  obtain ⟨t,pr,row⟩:=leftProof
  rw [K.reduce (tail w) pr,row]
  exact congrArg (contract capTerms) (funext (suffix_value K w))

theorem legs (w : List Move) : (IntegerPairings.legNumber w:Int)=24+wordCost w := by
  have costCount (v : List Move) : wordCost v=10*(v.count .A:Int)+6*(v.count .D:Int) := by
    induction v with
    | nil => rfl
    | cons m ws ih => cases m <;> simp [wordCost,cost] at ih ⊢ <;> omega
  rw [costCount,IntegerPairings.legNumber,DigonLaw.roster_count]
  simp; omega

/-- The exact claim at main.tex:3360–3363 for arbitrary binary words.
The integers n=2,3 have their literal graphs in `flower_and_theta`. -/
theorem physical_top (K : Laws) (w : List Move) : let p:=ofWord w; let b:=(IntegerPairings.legNumber w:Int)
    K.closed (partner p) (turnSheet p) b=2 ∧ ∀ i, b<i → K.closed (partner p) (turnSheet p) i=0 := by
  dsimp only
  rw [physical_coefficients,legs];exact fragment_leading_coefficient w

end MuThree.BinaryGeometry.DoubleDegree
