import MuThree.StripSixData

/-! Unbounded contraction of the geometrically generated six-state
Laurent rows, with the actual cap, interior and terminal interfaces determined
by adjacent marks. -/
set_option Elab.async false
namespace MuThree.StripSix
open MuThree.StripAxial MuThree.Double.Diagram
abbrev S := Fin 6
abbrev V := S→Int
abbrev Column := S→Int→Int

def height (j : S) : Int := (#[5,4,4,6,3,3] : Array Int)[j.val]!
def critical (i : S) : Int := if i.val=0 || i.val=3 then 1 else 0
def idx (n : Nat) : S := Fin.ofNat 6 n
def unit : Column := fun _ d=>if d=0 then 1 else 0
def ones : V := fun _=>1

def physical (r : Row) (x : Column) (d : Int) : Int :=
  (r.map (fun (j,e,c)=>(c:Int)*x (idx j) (d-e))).sum
def normalized (r : Row) (budget : V) (x : Column) (d : Int) : Int :=
  (r.map (fun (j,e,c)=>(c:Int)*x (idx j) (d-(budget (idx j)-e)))).sum
def level (r : Row) (budget : V) (d : Int) (x : V) : Int :=
  (r.map (fun (j,e,c)=>if budget (idx j)-e=d then (c:Int)*x (idx j) else 0)).sum
def bounded (r : Row) (budget : V) := r.all (fun (j,e,_)=>decide (0≤budget (idx j)-e ∧ (budget (idx j)-e)%2=0))
def stepBudget (i j : S) : Int := 6+height j-height i
def rightBudget (i _ : S) : Int := 18-height i
def obtained (t : Option Table) : Row := (t.map serialize).getD []
def sourceTail (b : Bool) : List Bool→Column
  | [],i=>physical (obtained (advance ⟨some b,none⟩ i)) unit
  | next::rest,i=>physical (obtained (advance ⟨some b,some next⟩ i)) (sourceTail next rest)
def sourceBracket : List Bool→Int→Int
  | []=>physical (obtained (cap ⟨none,none⟩)) unit
  | b::rest=>physical (obtained (cap ⟨none,some b⟩)) (sourceTail b rest)
def normTail (b : Bool) : List Bool→Column
  | [],i=>normalized (last b i) (rightBudget i) unit
  | next::rest,i=>normalized (mat b i) (stepBudget i) (normTail next rest)
def normBracket : List Bool→Int→Int
  | []=>normalized singleRow (fun _=>12) unit
  | b::rest=>normalized leftRow height (normTail b rest)
def headDegree (ms : List Bool) : Int := 6*((ms.length:Int)+1)+6
def tailDegree (ms : List Bool) (i : S) : Int := 18+6*(ms.length:Int)-height i

private theorem row_congr (r : Row) (f g : Entry→Int) (h : ∀ e∈r,f e=g e) :
    (r.map f).sum=(r.map g).sum := congrArg List.sum (List.map_congr_left h)

private theorem physical_tail (b : Bool) (ms : List Bool) (i : S) (d : Int) :
    sourceTail b ms i d=normTail b ms i (tailDegree ms i-d) := by
  induction ms generalizing b i d with
  | nil =>
    have term:=(axial_table_reductions.2 b).2 i |>.1
    simp only [sourceTail,normTail,obtained,term,Option.getD_some,physical,normalized]
    apply row_congr; rintro ⟨j,e,c⟩ _
    simp only [unit,rightBudget,tailDegree,List.length_nil,Int.natCast_zero,Int.mul_zero,Int.add_zero]
    have eq : d-e=0 ↔ 18-height i-d-(18-height i-e)=0 := by omega
    simp only [eq]
  | cons a ms ih =>
    have r:=(axial_table_reductions.2 b).2 i |>.2 a
    simp only [sourceTail,normTail,obtained,r,Option.getD_some,physical,normalized]
    apply row_congr;rintro ⟨j,e,c⟩ _
    rw [ih]
    apply congrArg (fun t=>(c:Int)*normTail a ms (idx j) t)
    simp only [tailDegree,stepBudget,List.length_cons,Int.natCast_add,Int.cast_ofNat_Int]
    omega

theorem physical_normalization (ms : List Bool) (d : Int) :
    sourceBracket ms d=normBracket ms (headDegree ms-d) := by
  cases ms with
  | nil =>
    simp only [sourceBracket,normBracket,obtained,axial_table_reductions.1,Option.getD_some,physical,normalized]
    apply row_congr;rintro ⟨j,e,c⟩ _
    simp only [unit,headDegree,List.length_nil,Int.natCast_zero,Int.zero_add]
    have eq : d-e=0 ↔ 6*1+6-d-(12-e)=0 := by omega
    simp only [eq]
  | cons b ms =>
    simp only [sourceBracket,normBracket,obtained,(axial_table_reductions.2 b).1,Option.getD_some,physical,normalized]
    apply row_congr;rintro ⟨j,e,c⟩ _
    rw [physical_tail]
    apply congrArg (fun t=>(c:Int)*normTail b ms (idx j) t)
    simp only [tailDegree,headDegree,List.length_cons,Int.natCast_add,Int.cast_ofNat_Int];omega

private theorem zero_sum {α : Type} (r : List α) (f : α→Int) (h : ∀ a∈r,f a=0) : (r.map f).sum=0 := by
  induction r with
  | nil => rfl
  | cons a r ih=>rw [List.map_cons,List.sum_cons,h a (by simp),ih (fun x hx=>h x (by simp [hx])),Int.zero_add]

private theorem high (r : Row) (b : V) (x : Column) (br : bounded r b=true)
    (tail : ∀ i d,d<0 → x i d=0) (d : Int) (hd : d<0) : normalized r b x d=0 := by
  apply zero_sum;rintro ⟨j,e,c⟩ hm
  dsimp only
  have ok:=of_decide_eq_true (List.all_eq_true.mp br (j,e,c) hm)
  try dsimp only at ok
  have hn : d-(b (idx j)-e)<0 := by omega
  rw [tail _ _ hn,Int.mul_zero]

private theorem zero_jet (r : Row) (b : V) (x : Column) (br : bounded r b=true)
    (tail : ∀ i d,d<0 → x i d=0) :
    normalized r b x 0=level r b 0 (fun i=>x i 0) := by
  apply row_congr;rintro ⟨j,e,c⟩ hm
  dsimp only
  have ok:=of_decide_eq_true (List.all_eq_true.mp br (j,e,c) hm)
  try dsimp only at ok
  by_cases z : b (idx j)-e=0
  · rw [z,Int.sub_zero,if_pos rfl]
  · rw [if_neg z,tail _ _ (by omega),Int.mul_zero]

private theorem sum_plus {α : Type} (r : List α) (f g : α→Int) :
    (r.map (fun a=>f a+g a)).sum=(r.map f).sum+(r.map g).sum := by
  induction r with
  | nil => rfl
  | cons a r ih=>simp only [List.map_cons,List.sum_cons,ih];omega

private theorem two_jet (r : Row) (b : V) (x : Column) (br : bounded r b=true)
    (tail : ∀ i d,d<0 → x i d=0) :
    normalized r b x 2=level r b 0 (fun i=>x i 2)+level r b 2 (fun i=>x i 0) := by
  unfold normalized level
  rw [←sum_plus]
  apply row_congr;rintro ⟨j,e,c⟩ hm
  dsimp only
  have ok:=of_decide_eq_true (List.all_eq_true.mp br (j,e,c) hm)
  try dsimp only at ok
  by_cases z : b (idx j)-e=0
  · simp only [z,Int.sub_zero,if_pos rfl,show (0:Int)≠2 by decide,if_false,if_true,Int.add_zero]
  by_cases t : b (idx j)-e=2
  · simp only [t,show (2:Int)≠0 by decide,if_false,if_pos rfl,Int.sub_self,Int.zero_add,if_true]
  · rw [if_neg t,if_neg z,tail _ _ (by omega),Int.mul_zero,Int.zero_add]

def M (b : Bool) (q : Int) (v : V) (i : S) := level (mat b i) (stepBudget i) q v
def R (b : Bool) (q : Int) (i : S) := level (last b i) (rightBudget i) q ones
def L (q : Int) (v : V) := level leftRow height q v
def single (q : Int) := level singleRow (fun _=>12) q ones
def g : V := fun i=>(#[61,0,26,62,0,0] : Array Int)[i.val]!
def h : V := fun i=>(#[2,0,1,2,0,0] : Array Int)[i.val]!
private theorem cap_bound : bounded leftRow height=true := by native_decide
private theorem single_bound : bounded singleRow (fun _=>12)=true := by native_decide
private theorem all_bounds :
    ∀ (b : Bool) (i : S), bounded (mat b i) (stepBudget i)=true ∧ bounded (last b i) (rightBudget i)=true := by native_decide
private theorem parts_bound (b : Bool) (i : S) : bounded (mat b i) (stepBudget i)=true ∧ bounded (last b i) (rightBudget i)=true := all_bounds b i

private theorem data :
    (∀ b i,R b 0 i=critical i ∧ M b 0 critical i=critical i) ∧
    L 0 critical=2 ∧ single 0=2 ∧ single 2=80 ∧
    (∀ i,M true 0 (R true 2) i + M true 2 critical i=R true 2 i+g i) ∧
    (∀ i,M true 0 g i=g i+52*h i) ∧ (∀ i,M true 0 h i=3*h i) ∧
    L 0 (R true 2) + L 2 critical=209 ∧ L 0 g=357 ∧ L 0 h=13 := by native_decide

private theorem unit_high (i : S) (d : Int) (h : d<0) : unit i d=0 := if_neg (by omega)
private theorem tail_high (b : Bool) (ms : List Bool) : ∀ i d,d<0 → normTail b ms i d=0 := by
  induction ms generalizing b with
  | nil=>exact fun i d hd=>high _ _ unit (parts_bound b i).2 unit_high _ hd
  | cons a ms ih=>exact fun i d hd=>high _ _ _ (parts_bound b i).1 (ih a) _ hd

private theorem tail_head (b : Bool) (ms : List Bool) : ∀ i,normTail b ms i 0=critical i := by
  induction ms generalizing b with
  | nil=>
    intro i
    exact (zero_jet _ _ _ (parts_bound b i).2 unit_high).trans (data.1 b i).1
  | cons a ms ih=>
    intro i
    have z:=zero_jet _ _ _ (parts_bound b i).1 (tail_high a ms)
    change normTail b (a::ms) i 0=M b 0 (fun i=>normTail a ms i 0) i at z
    rw [funext (ih a)] at z
    exact z.trans (data.1 b i).2

theorem axial_chain_double (ms : List Bool) :
    sourceBracket ms (headDegree ms)=2 ∧ ∀ d,headDegree ms<d → sourceBracket ms d=0 := by
  constructor
  · rw [physical_normalization,Int.sub_self]
    cases ms with
    | nil=>exact (zero_jet _ _ _ single_bound unit_high).trans data.2.2.1
    | cons b ms=>
      have z:=zero_jet _ _ _ cap_bound (tail_high b ms)
      change normBracket (b::ms) 0=L 0 (fun i=>normTail b ms i 0) at z
      rw [funext (tail_head b ms)] at z;exact z.trans data.2.1
  · intro d hd;rw [physical_normalization]
    cases ms with
    | nil=>exact high _ _ _ single_bound unit_high _ (by omega)
    | cons b ms=>exact high _ _ _ cap_bound (tail_high b ms) _ (by omega)

private theorem zero_level (r : Row) (b : V) (d : Int) : level r b d (fun _=>0)=0 := by
  apply zero_sum;rintro ⟨j,e,c⟩ _;simp
private theorem level_combination (r : Row) (b : V) (q : Int) (u v w : V) (a t : Int) :
    level r b q (fun i=>u i+a*v i+t*w i)=level r b q u+a*level r b q v+t*level r b q w := by
  induction r with
  | nil => simp [level]
  | cons z r ih =>
    obtain ⟨j,e,c⟩:=z
    have add_one (f : V) : level ((j,e,c)::r) b q f=
        (if b (idx j)-e=q then (c:Int)*f (idx j) else 0)+level r b q f := rfl
    simp only [add_one,ih]
    by_cases yes : b (idx j)-e=q <;>
      simp [yes,Int.mul_add,Int.add_mul,Int.mul_left_comm,Int.add_assoc,Int.add_left_comm,Int.add_comm]

def coefficientFactor (k : Nat) : Int := 13*(3^k-1-2*(k:Int))
private theorem top_tail_two (k : Nat) (i : S) :
    normTail true (List.replicate k true) i 2=R true 2 i+(k:Int)*g i+coefficientFactor k*h i := by
  obtain ⟨_,_,_,_,rOne,gOne,hOne,_⟩:=data
  induction k generalizing i with
  | zero =>
    have u:=two_jet _ _ _ (parts_bound true i).2 unit_high
    change normTail true [] i 2=level (last true i) (rightBudget i) 0 (fun _=>0)+R true 2 i at u
    rw [zero_level,Int.zero_add] at u
    simpa [coefficientFactor] using u
  | succ k ih =>
    let ms:=List.replicate k true
    have u:=two_jet _ _ _ (parts_bound true i).1 (tail_high true ms)
    change normTail true (true::ms) i 2=M true 0 (fun i=>normTail true ms i 2) i+M true 2 (fun i=>normTail true ms i 0) i at u
    rw [funext (tail_head true ms)] at u
    have form : (fun i=>normTail true ms i 2) = fun i=>R true 2 i+(k:Int)*g i+coefficientFactor k*h i := funext ih
    rw [form] at u
    have step:=level_combination (mat true i) (stepBudget i) 0 (R true 2) g h (k:Int) (coefficientFactor k)
    change M true 0 _ i=M true 0 _ i+(k:Int)*M true 0 g i+coefficientFactor k*M true 0 h i at step
    rw [step,gOne,hOne] at u
    rw [List.replicate_succ]
    change normTail true (true::ms) i 2=_
    rw [u]
    have combine:=rOne i
    simp only [coefficientFactor,Int.pow_succ,Int.natCast_succ]
    grind

/-- The manuscript's six-state normalized bracket also yields the second
coefficient on every all-top chain. -/
theorem axial_second (k : Nat) :
    sourceBracket (List.replicate (k+1) true) (headDegree (List.replicate (k+1) true)-2)=
      169*3^k+19*((k:Int)+2)+2 := by
  rw [physical_normalization]
  have cancel (a : Int) : a-(a-2)=2 := by omega
  rw [cancel,List.replicate_succ]
  let ms:=List.replicate k true
  have u:=two_jet _ _ _ cap_bound (tail_high true ms)
  change normBracket (true::ms) 2=L 0 (fun i=>normTail true ms i 2)+L 2 (fun i=>normTail true ms i 0) at u
  rw [funext (tail_head true ms),funext (top_tail_two k)] at u
  have step:=level_combination leftRow height 0 (R true 2) g h (k:Int) (coefficientFactor k)
  change L 0 _=L 0 (R true 2)+(k:Int)*L 0 g+coefficientFactor k*L 0 h at step
  obtain ⟨_,_,_,_,_,_,_,base,gL,hL⟩:=data
  rw [step,gL,hL] at u
  rw [show normBracket (true::List.replicate k true) 2=normBracket (true::ms) 2 from rfl,u]
  unfold coefficientFactor
  omega

theorem axial_second_single : sourceBracket [] 10=80 := by
  rw [physical_normalization]
  change normalized singleRow (fun _=>12) unit 2=80
  have e:=two_jet _ _ _ single_bound unit_high
  change normalized singleRow _ unit 2=level singleRow _ 0 (fun _=>0)+single 2 at e
  rw [zero_level,Int.zero_add] at e
  exact e.trans data.2.2.2.1

end MuThree.StripSix
