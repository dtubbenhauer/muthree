import MuThree.StripLeadingFork

/-! The weights of every physical standard coordinate. Each primitive
piece, the matching and the exterior fork preserve the two Cartan weight
differences, so the closed positive tensors are supported on balanced words. -/
set_option Elab.async false
namespace MuThree.StripMass.Weight
open WebMu WebMu.Laurent WebMu.Revised WebMu.Revised.Algebra WebMu.Revised.Bar
open MuThree.StripMass.Circuits

def charge (color a : Nat) : Int := (if color=a then 1 else 0)-(if a=2 then 1 else 0)
def weight (color : Nat) : Signs→WebMu.Word→Int
  | [],_ => 0
  | _,[] => 0
  | sign::s,a::w => (if sign then charge color a else -charge color (2-a)) + weight color s w

private theorem weight_cat (color : Nat) (s t : Signs) (x y : WebMu.Word) (h : x.length=s.length) :
    weight color (s++t) (x++y)=weight color s x+weight color t y := by
  induction s generalizing x with
  | nil => have nil:=List.length_eq_zero_iff.mp h; subst x;simp [weight]
  | cons a s ih =>
    cases x with
    | nil => simp at h
    | cons j x => simp only [List.length_cons,Nat.add_right_cancel_iff] at h
                  simp [weight,ih _ h,Int.add_assoc]

def Hom {s t : Signs} (f : Circuit s t) := ∀ (u w : WebMu.Word),
  validWord s.length u=true → validWord t.length w=true →
  ∀ a : Fin 2,weight a t w≠weight a s u → Circuits.coordinate f u w=0

private theorem identity (s : Signs) : Hom (.identity s) := by
  intro u w hu hw a e
  have n : u≠w := fun eq=>e (eq ▸ rfl)
  simp [Circuits.coordinate,realization_eval_identity,n]

private theorem chain (R : BarReferences) (A : AtomicCoordinates R) {s t v : Signs}
    {f : Circuit s t} {g : Circuit t v} (hf : Hom f) (hg : Hom g) : Hom (.compose f g) := by
  intro u w hu hw a unequal
  have sup:=(A.circuit_matrix f u hu).1
  change ofList ((bindSparse (evalSparse f u) (evalSparse g)).getD w [])=0
  rw [bindSparse_poly]
  apply total_eq_zero_of_each
  rintro ⟨y,l⟩ mem
  have data:=entry_lookup (evalSparse f u) y l mem
  change ofList ((evalSparse g y).getD w [])*ofList l=0
  by_cases hz : ofList l=0
  · rw [hz,poly_mul_zero]
  have ny : Circuits.coordinate f u y≠0 := by simpa only [Circuits.coordinate,data] using hz
  have hy:=sup y ny
  have equal : weight a t y=weight a s u := Classical.byContradiction (fun ne=>ny (hf u y hu hy a ne))
  have g0:=hg y w hy hw a (fun eq=>unequal (eq.trans equal))
  change Circuits.coordinate g y w*ofList l=0
  rw [g0,poly_zero_mul]

private theorem tensor (R : BarReferences) (A : AtomicCoordinates R) {r s t v : Signs}
    {f : Circuit r s} {g : Circuit t v} (hf : Hom f) (hg : Hom g) : Hom (.tensor f g) := by
  intro u w hu hw a unequal
  let x:=u.take r.length; let y:=u.drop r.length
  let p:=w.take s.length; let q:=w.drop s.length
  have i:=Strip.valid_split r.length t.length u (by simpa only [List.length_append] using hu)
  have o:=Strip.valid_split s.length v.length w (by simpa only [List.length_append] using hw)
  have lx:=((Bar.validWord_iff _ _).mp i.1).1
  have lp:=((Bar.validWord_iff _ _).mp o.1).1
  have ws : p++q=w := List.take_append_drop _ _
  have us : x++y=u := List.take_append_drop _ _
  have formula : Circuits.coordinate (.tensor f g) u w=Circuits.coordinate f x p*Circuits.coordinate g y q := by
    change ofList ((tensorProduct (evalSparse f x) (evalSparse g y)).getD w [])=_
    rw [←ws,tensorProduct_split s.length _ _ p q (A.circuit_matrix f x i.1).1 lp]
    rfl
  rw [formula]
  rw [←ws,←us,weight_cat _ _ _ _ _ lp,weight_cat _ _ _ _ _ lx] at unequal
  by_cases head : weight a s p=weight a r x
  · have ne : weight a v q≠weight a t y := by intro he;apply unequal;rw [head,he]
    rw [hg y q i.2 o.2 a ne,poly_mul_zero]
  · rw [hf x p i.1 o.1 a head,poly_zero_mul]

private theorem subtract {s t : Signs} {f g : Circuit s t} (hf : Hom f) (hg : Hom g) : Hom (.add f (.neg g)) := by
  intro u w hu hw a unequal
  have zf:=hf u w hu hw a unequal
  have zg:=hg u w hu hw a unequal
  simp only [Circuits.coordinate,realization_eval_add,realization_eval_neg]
  change Circuits.coordinate f u w+Circuits.coordinate g u w*_=0
  rw [zf,zg,poly_zero_mul,poly_zero_add]

private def localTest {s t : Signs} (f : Circuit s t) := (completeWords s.length).all (fun u=>
  (evalSparse f u).toList.all (fun (w,_)=>weight 0 t w==weight 0 s u && weight 1 t w==weight 1 s u))
private theorem of_test {s t : Signs} (f : Circuit s t) (check : localTest f=true) : Hom f := by
  intro u w hu hw a unequal
  by_cases z : (evalSparse f u).getD w []=[]
  · change ofList _=0;rw [z,ofList_empty]
  have r:=List.all_eq_true.mp check u ((completeWords_mem _ _).mpr hu)
  have row := map_valid_nonzero (evalSparse f u) (fun w=>weight 0 t w==weight 0 s u && weight 1 t w==weight 1 s u) r w z
  simp only [Bool.and_eq_true,beq_iff_eq] at row
  have bits : a.val=0 ∨ a.val=1 := by omega
  rcases bits with zero|one
  · exact False.elim (unequal (zero ▸ row.1))
  · exact False.elim (unequal (one ▸ row.2))

private def rawFork : Circuit [false] [true,true] := .down _ _ [(.y,0)] (by decide)
private def boxChecks :=
  [localTest (web leftData),localTest (web cellData),localTest (web rightData),
   localTest (matching leftData),localTest (matching cellData),localTest (matching rightData),localTest rawFork]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem boxes : boxChecks.all id=true := by native_decide

private theorem typed_pieces :
    Hom (web leftData) ∧ Hom (web cellData) ∧ Hom (web rightData) ∧
    Hom (matching leftData) ∧ Hom (matching cellData) ∧ Hom (matching rightData) ∧ Hom rawFork := by
  have b:=boxes
  simp only [boxChecks,List.all_cons,List.all_nil,id_eq,Bool.and_eq_true,and_true] at b
  exact ⟨of_test _ b.1,of_test _ b.2.1,of_test _ b.2.2.1,of_test _ b.2.2.2.1,of_test _ b.2.2.2.2.1,
    of_test _ b.2.2.2.2.2.1,of_test _ b.2.2.2.2.2.2⟩

private theorem splice_hom (R : BarReferences) (A : AtomicCoordinates R)
    {s top seam bot t : Signs} {f : Circuit s (top++(seam++bot))} {g : Circuit seam t}
    (hf : Hom f) (hg : Hom g) : Hom (Circuits.insert f g) :=
  chain R A hf (tensor R A (identity top) (tensor R A hg (identity bot)))

private theorem center_hom (R : BarReferences) (A : AtomicCoordinates R) (k : Nat) :
    Hom (signedTail k) ∧ Hom (matchingTail k) := by
  induction k with
  | zero => exact ⟨typed_pieces.2.2.1,typed_pieces.2.2.2.2.2.1⟩
  | succ k ih => exact ⟨splice_hom R A typed_pieces.2.1 ih.1,splice_hom R A typed_pieces.2.2.2.2.1 ih.2⟩

private theorem fork_hom (R : BarReferences) (A : AtomicCoordinates R) (s : Signs) : Hom (fork s) := by
  induction s with
  | nil => exact identity []
  | cons b s ih =>
    cases b
    · exact tensor R A typed_pieces.2.2.2.2.2.2 ih
    · exact tensor R A (identity [true]) ih

theorem corrected_hom (R : BarReferences) (A : AtomicCoordinates R) (k : Nat) : Hom (corrected k) :=
  let pieces:=center_hom R A k
  chain R A (subtract (splice_hom R A typed_pieces.1 pieces.1)
    (splice_hom R A typed_pieces.2.2.2.1 pieces.2)) (fork_hom R A _)

end MuThree.StripMass.Weight
