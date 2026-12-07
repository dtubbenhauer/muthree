import MuThree.StripFork

/-! Exact first and mixed squared-coordinate generating functions through
the physical boundary forks, for all signed tensors at every degree. -/
set_option maxHeartbeats 2000000
namespace MuThree.StripMass.Circuits
open WebMu WebMu.Revised WebMu.Revised.Algebra WebMu.Revised.Bar

/-- Sum over A,B,C at each ordered boundary position. -/
def wordSum : Nat → (WebMu.Word→Poly) → Poly
  | 0,f => f []
  | n+1,f => wordSum n (fun w => f (0::w))+
      (wordSum n (fun w => f (1::w))+wordSum n (fun w => f (2::w)))

private theorem push_sum (n : Nat) (c : Poly) (f : WebMu.Word→Poly) :
    wordSum n (fun w => c*f w)=c*wordSum n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [wordSum,ih,poly_mul_add]

private theorem sum_none (n : Nat) : wordSum n (fun _ => 0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [wordSum,ih]

private theorem sum_valid (n : Nat) (f g : WebMu.Word→Poly) (h : ∀ w, validWord n w=true → f w=g w) :
    wordSum n f=wordSum n g := by
  induction n generalizing f g with
  | zero => exact h [] (by decide)
  | succ n ih =>
    have step (i : Nat) (lt : i<3) (w : WebMu.Word) (hw : validWord n w=true) : f (i::w)=g (i::w) := by
      apply h; obtain ⟨hl,ht⟩ := (Bar.validWord_iff _ _).mp hw
      apply (Bar.validWord_iff _ _).mpr
      exact ⟨by simp [hl],fun a ha => by rcases List.mem_cons.mp ha with rfl|ha; exact lt; exact ht _ ha⟩
    unfold wordSum
    rw [ih _ _ (step 0 (by decide)),ih _ _ (step 1 (by decide)),ih _ _ (step 2 (by decide))]

def imageWord (s : Signs) (f : WebMu.Word→Poly) (w : WebMu.Word) : Poly :=
  match unfork s w with | none => 0 | some (u,d) => weightAt d * f u

private theorem push_positive (s : Signs) (f : WebMu.Word→Poly) (x : Nat) (w : WebMu.Word) :
    imageWord (true::s) f (x::w)=imageWord s (fun u => f (x::u)) w := by
  unfold imageWord; cases h : unfork s w <;> simp [unfork,h]

private theorem push_negative (s : Signs) (f : WebMu.Word→Poly) (x y : Nat) (w : WebMu.Word) :
    imageWord (false::s) f (x::y::w) = if x=y then 0 else
      weightAt (if x<y then 0 else 1) * imageWord s (fun u => f ((x+y-1)::u)) w := by
  by_cases e : x=y
  · simp [imageWord,unfork,e]
  cases h : unfork s w with
  | none => simp [imageWord,unfork,h,e]
  | some p =>
    obtain ⟨u,k⟩:=p
    have addW (a b : Nat) : weightAt a * weightAt b=weightAt (a+b) := by
      change ofList (Laurent.mul (Laurent.monomial (-(a:Int))) (Laurent.monomial (-(b:Int))))=_
      simp [weightAt,Laurent.monomial,Laurent.mul,Laurent.shiftScale,Int.add_comm,Int.neg_add]
    simp [imageWord,unfork,h,e,←poly_mul_assoc,addW]

def moment (squared : Bool) (x y : Poly) : Poly := if squared then x*y else x

private theorem left_comm (x y z : Poly) : x + (y+z)=y+(x+z) := by
  rw [←poly_add_assoc,poly_add_comm x y,poly_add_assoc]
private theorem left_mul (x y z : Poly) : x*(y*z)=y*(x*z) := by
  rw [←poly_mul_assoc,poly_mul_comm x y,poly_mul_assoc]
private theorem weigh_moment (b : Bool) (c x y : Poly) :
    moment b (c*x) (c*y)=moment b c c*moment b x y := by
  cases b <;> simp [moment,poly_mul_assoc,left_mul,poly_mul_comm]

def forkFactor (squared : Bool) : Signs → Poly
  | [] => 1
  | true::s => forkFactor squared s
  | false::s => (1+moment squared (weightAt 1) (weightAt 1))*forkFactor squared s

private theorem one_weight : weightAt 0=1 := rfl

/-- Bilinearity and conservation of each signed input separately. For a
negative leg this gives the factor 1+v⁻¹ for a first moment and 1+v⁻² for
a mixed or squared moment. -/
theorem image_moments (b : Bool) (s : Signs) (f g : WebMu.Word→Poly) :
    wordSum (forkSigns s).length (fun w => moment b (imageWord s f w) (imageWord s g w)) =
      forkFactor b s * wordSum s.length (fun u => moment b (f u) (g u)) := by
  induction s generalizing f g with
  | nil =>
    simp [wordSum,forkSigns,forkFactor,imageWord,unfork,one_weight]
  | cons t s ih =>
    cases t with
    | true =>
      simp only [forkSigns,List.length_cons,wordSum,push_positive,forkFactor,ih,poly_mul_add]
    | false =>
      simp only [forkSigns,List.length_cons,wordSum,push_negative,forkFactor]
      simp only [Nat.reduceEqDiff,if_true,if_false,Nat.reduceLT,
        Nat.reduceAdd,Nat.reduceSub,one_weight,poly_one_mul,weigh_moment]
      have zz : moment b 0 0=0 := by cases b <;> simp [moment]
      simp only [zz,sum_none,push_sum,ih,poly_zero_add,poly_add_zero]
      simp only [poly_add_mul,poly_mul_add,poly_one_mul,poly_mul_assoc]
      simp only [poly_add_assoc,left_comm,poly_add_comm]

/-- Moments of the physical circuit applied to arbitrary signed tensors, in
the original ordered standard bases. -/
theorem fork_moments (R : BarReferences) (A : AtomicCoordinates R) (b : Bool) (s : Signs) (m n : Tensor)
    (hm : Supported s.length m) (hn : Supported s.length n) :
    wordSum (forkSigns s).length (fun w =>
      moment b (ofList ((bindSparse m (evalSparse (fork s))).getD w []))
        (ofList ((bindSparse n (evalSparse (fork s))).getD w []))) =
    forkFactor b s * wordSum s.length (fun u => moment b (ofList (m.getD u [])) (ofList (n.getD u []))) := by
  apply Eq.trans _ (image_moments b s _ _)
  apply sum_valid; intro w hw
  rw [fork_image R A _ _ hm _ hw,fork_image R A _ _ hn _ hw]
  rfl

end MuThree.StripMass.Circuits
