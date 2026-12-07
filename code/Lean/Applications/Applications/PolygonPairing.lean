import Applications.PolygonContacts
import Applications.RedGenerators

/-! Lemma 3G.2. Physical cell and rim prisms, one actual matched digon
per marked corner, and the red graph of their original polygon sides. -/
noncomputable section
namespace MuThree.Application.Polygon
open BinaryGeometry BinaryGeometry.Web BinaryGeometry.PrismCut BinaryGeometry.PrismFold
open BinaryGeometry.PrismEvaluation BinaryGeometry.DigonLaw BinaryGeometry.Pairing BinaryGeometry.Robert
open MuThree.PrismRungs MuThree.Prisms MuThree.MixedHom

def bare {n} (T : Dissection n) : RedGrading.Graph where
  v := Fintype.card (Seed T)
  e := Fintype.card (ActualEdge T)
  ends i :=
    let e := (Fintype.equivFin (ActualEdge T)).symm i
    ((Fintype.equivFin _) (endpoints T e).1,(Fintype.equivFin _) (endpoints T e).2)
  half _ := 0

def markedAt {n} {T : Dissection n} (m : Seed T→Bool) (v : Fin (Fintype.card (Seed T))) :=
  m ((Fintype.equivFin _).symm v)

def red {n} (T : Dissection n) (m : Seed T→Bool) : RedGrading.Graph :=
  {bare T with half := fun v=>RedGrading.degree (bare T) v+(markedAt m v).toNat}

theorem gray {n} (T : Dissection n) (m : Seed T→Bool) (v : Fin (red T m).v) :
    RedGrading.grayPairs (red T m) v=(markedAt m v).toNat := by
  change RedGrading.degree (bare T) v+_ - RedGrading.degree (bare T) v=_
  omega

def Marked {n} {T : Dissection n} (m : Seed T→Bool) := {v : Seed T // m v=true}
instance markFinite {n} {T : Dissection n} (m : Seed T→Bool) : Fintype (Marked m) := by
  classical unfold Marked; infer_instance

def markPorts {n} (T : Dissection n) (m : Seed T→Bool) (x : Marked m × Bool) := rimPorts T (x.1.val,x.2)

theorem markPorts_inj {n} (T : Dissection n) (m : Seed T→Bool) : Function.Injective (markPorts T m) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ eqn
  have e := ports_distinct T eqn
  exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg (fun p : Seed T × Bool=>p.2) e)

def pattern {n} (T : Dissection n) (m : Seed T→Bool) : Pattern (Hub T) (Marked m) where
  base := stage T n
  site f := if h : ∃x,markPorts T m x=f then some h.choose else none
  port := markPorts T m
  decode x := by
    have yes : ∃y,markPorts T m y=markPorts T m x := ⟨x,rfl⟩
    simp only [dif_pos yes,Option.some.injEq]
    exact markPorts_inj _ _ yes.choose_spec
  encode f x := by
    split
    · rename_i h; rintro ⟨⟩; exact h.choose_spec
    · simp
  ends x b := ports_pair T x.val b
  live x := ports_live T (x.1.val,x.2)

def markedList {n} {T : Dissection n} (m : Seed T→Bool) : List (Marked m) :=
  (List.finRange (Fintype.card (Marked m))).map (Fintype.equivFin (Marked m)).symm

def mixed {n} (T : Dissection n) (m : Seed T→Bool) := patch (pattern T m) (markedList m)

abbrev Leg {n} {T : Dissection n} (m : Seed T→Bool) := Marked m × Bool
def matching {n} {T : Dissection n} (m : Seed T→Bool) (x : Leg m) := (x.1,!x.2)

private theorem mark_sum {n} (T : Dissection n) (m : Seed T→Bool) :
    ((List.finRange (red T m).v).map (RedGrading.grayPairs (red T m))).sum=Fintype.card (Marked m) := by
  classical
  simp only [←List.ofFn_eq_map,List.sum_ofFn,gray]
  calc
    _ = ∑a : Seed T, (m a).toNat := by apply Fintype.sum_equiv (Fintype.equivFin _).symm; intro i; rfl
    _ = Fintype.card {a : Seed T // m a=true} := by
      have bit (b : Bool) : b.toNat=if b then 1 else 0 := by cases b <;> rfl
      simp [bit,Finset.sum_boole,Fintype.card_subtype]

theorem exact_graph {n} (T : Dissection n) (m : Seed T→Bool) (o : Fin (red T m).e→Bool)
    (outdegree : ∀v,RedGrading.level (red T m) o v=0) : RedGrading.Exact (red T m) := by
  refine ⟨o,?_,?_⟩
  · simp [RedGrading.fitting,outdegree]
  · simp only [RedGrading.total,←List.ofFn_eq_map,List.sum_ofFn,outdegree,Finset.sum_const_zero]

theorem number_of_marks {n} (T : Dissection n) (m : Seed T→Bool)
    (fit : RedGrading.Exact (red T m)) : Fintype.card (Marked m) + n=Fintype.card (Seed T) := by
  have paired (v) : RedGrading.degree (red T m) v≤(red T m).half v := Nat.le_add_right _ _
  have h := RedGrading.degree_adjustment (red T m) paired fit
  rw [mark_sum] at h
  change -2*(Fintype.card (Seed T):ℤ)+Fintype.card (ActualEdge T)+Fintype.card (Marked m)=0 at h
  have v := seeds_card T
  have e := edges_card T
  omega

theorem mixed_monic {n} (T : Dissection n) (m : Seed T→Bool) (S : Spider)
    (E : PlanarEvaluation S) (D : Rules E) (fit : RedGrading.Exact (red T m)) :
    Monic (E.bracket (mixed T m)) (2*(Fintype.card (Marked m):ℤ)) := by
  let P := pattern T m
  have base := stage_monic T S E n le_rfl
  have ret := D.labels _ _ (empty_patch P)
  have first : Monic (E.bracket (patch P [])) ((perimeterSum T:ℤ)-3*n) := by rw [←ret];exact base
  have fold (xs : List (Marked m)) (distinct : xs.Nodup) :
      Monic (E.bracket (patch P xs)) ((perimeterSum T:ℤ)-3*n+xs.length) := by
    induction xs with
    | nil => simpa using first
    | cons x xs ih =>
      rw [D.digon _ _ _ distinct.not_mem]
      have result := monic_mul two_top (ih distinct.of_cons)
      convert result using 1 <;> simp <;> omega
  have nd := (List.nodup_finRange _).map (Fintype.equivFin (Marked m)).symm.injective
  have top := fold (markedList m) nd
  have marks := number_of_marks T m fit
  have vertices := seeds_card T
  have len : (markedList m).length=Fintype.card (Marked m) := by simp [markedList]
  change Monic (E.bracket (patch P (markedList m))) _
  convert top using 1 <;> omega

/-- Red contacts run across the old sides of cells. Every doubled short
arc is instead the new middle edge between the two newly inserted hubs
of a marked peripheral edge. These are disjoint classes of actual flags. -/
def shortArc {n} {T : Dissection n} {m : Seed T→Bool} :
    PatchHub (Hub T) (Marked m) × Port → Bool
  | (.inl _,_) => false
  | (.inr (_,b),k) => decide (arcType b k=.middle)

def redFlag {n} (T : Dissection n) (e : ActualEdge T) (bank : Bool) : Hub T × Port :=
  if bank then (stage T n).partner (.inner e.val,.across) else (.inner e.val,.across)

def contactFlag {n} (T : Dissection n) (m : Seed T→Bool) (e : ActualEdge T) (bank : Bool) :
    PatchHub (Hub T) (Marked m) × Port :=
  (.inl (redFlag T e bank).1,(redFlag T e bank).2)

theorem material_contacts {n} (T : Dissection n) (e : ActualEdge T) (bank : Bool) :
    (redFlag T e bank).2=.across ∧ tail T (redFlag T e bank).1=
      (if bank then (endpoints T e).2 else (endpoints T e).1) := by
  cases bank
  · exact ⟨rfl,rfl⟩
  · exact actual_contact T e

private theorem no_rim_site_across {n} (T : Dissection n) (m : Seed T→Bool) (v : Hub T) :
    (pattern T m).site (v,.across)=none := by
  have impossible : ¬∃x,markPorts T m x=(v,.across) := by
    rintro ⟨⟨u,b⟩,eqn⟩
    have same := congrArg (fun x : Hub T × Port=>x.2) eqn
    cases b with
    | false =>
      change Port.forward=Port.across at same
      contradiction
    | true =>
      obtain ⟨q,ret,_⟩ := rim_stage T n ((outerCorner T).symm u.val).val
      change ((stage T n).partner (outerFlag T u.val)).2=.across at same
      unfold outerFlag at same
      rw [ret] at same
      contradiction
  simp only [pattern,dif_neg impossible]

theorem real_contact_partner {n} (T : Dissection n) (m : Seed T→Bool) (e : ActualEdge T) :
    (mixed T m).partner (contactFlag T m e false)=contactFlag T m e true := by
  simp only [mixed,patch,contactFlag,redFlag,Bool.false_eq_true,↓reduceIte,Prod.fst,Prod.snd,
    no_rim_site_across]
  rfl

def drawing {n} (T : Dissection n) (m : Seed T→Bool) (fit : RedGrading.Exact (red T m)) :
    RedPigmentMovie.Drawing (red T m) where
  paired v := Nat.le_add_right _ _
  circleOrDigon v := by rw [gray]; cases markedAt m v <;> decide
  exact := fit
  bipart i := value T ((Fintype.equivFin _).symm i).val
  opposite i := by simpa [red,bare] using opposite_colors T ((Fintype.equivFin _).symm i)
  shortLanding e b := shortArc (contactFlag T m ((Fintype.equivFin _).symm e) b)
  noContact _ _ := rfl
  arcs := Fintype.card (Marked m)

theorem full_polygon {n} (T : Dissection n) (m : Seed T→Bool) (S : Spider) (E : PlanarEvaluation S)
    (D : Rules E) (fit : RedGrading.Exact (red T m))
    (F : RedGenerators.Foams (drawing T m fit) (E.bracket (mixed T m)))
    (resolution : TermLaw _ (Affine.bitWords (red T m).e) (RedGrading.fitting (red T m))
      (F.pair.compose (RedGenerators.proj _ F) (RedGenerators.inc _ F))) :
    Fintype.card (Leg m)=2*(Fintype.card (Seed T)-(n+1)+1) ∧
    FullAt F.pair.pair (RedGenerators.inc _ F) (RedGenerators.proj _ F)
      (((Affine.bitWords (red T m).e).filter (RedGrading.fitting (red T m))).length) := by
  have count := number_of_marks T m fit
  have pool := seeds_card T
  have pos : n+1≤Fintype.card (Seed T) := by
    have lower : 6*(n+1)≤perimeterSum T := by
      unfold perimeterSum size
      simp only [←List.ofFn_eq_map,List.sum_ofFn,Finset.sum_add_distrib,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,smul_eq_mul]
      rw [Nat.mul_comm 6]
      exact Nat.le_add_right _ _
    omega
  refine ⟨by simp only [Fintype.card_prod,Fintype.card_bool]; omega,?_⟩
  obtain ⟨igen,pgen⟩ := RedGenerators.generators _ F (mixed_monic T m S E D fit)
  let z := F.pair.compose (RedGenerators.proj _ F) (RedGenerators.inc _ F)
  let N := ((Affine.bitWords (red T m).e).filter (RedGrading.fitting (red T m))).length
  have measured : z.natAbs=N := by
    have eqn := rationalize_faithful resolution.resolution
    rw [funext resolution.contributes,red_terms] at eqn
    change z=_ at eqn
    rw [eqn]
    cases resolution.negative <;> simp [N]
  have signed : z=(N:ℤ) ∨ z= -(N:ℤ) := by omega
  refine ⟨igen,pgen,measured,?_⟩
  intro w
  constructor
  · rintro ⟨p,i,rfl⟩
    obtain ⟨a,rfl⟩ := pgen p
    obtain ⟨b,rfl⟩ := igen i
    change (N:ℤ)∣F.pair.compose (scale _ a _) (scale _ b _)
    rw [F.pair.left,F.pair.right]
    change (N:ℤ)∣a*(b*z)
    rcases signed with s|s
    · exact ⟨a*b,by rw [s]; ring⟩
    · exact ⟨-(a*b),by rw [s]; ring⟩
  · rintro ⟨a,rfl⟩
    rcases signed with s|s
    · exact ⟨scale _ a (RedGenerators.proj _ F),RedGenerators.inc _ F,by rw [F.pair.pair.left,show F.pair.pair.scalar (RedGenerators.proj _ F) (RedGenerators.inc _ F)=z from rfl,s,mul_comm]⟩
    · exact ⟨scale _ (-a) (RedGenerators.proj _ F),RedGenerators.inc _ F,by rw [F.pair.pair.left,show F.pair.pair.scalar (RedGenerators.proj _ F) (RedGenerators.inc _ F)=z from rfl,s,neg_mul_neg,mul_comm]⟩

end MuThree.Application.Polygon
