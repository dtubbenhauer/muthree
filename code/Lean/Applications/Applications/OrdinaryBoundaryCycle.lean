import Applications.OrdinaryBoundaryScan

/-! Construction of a clockwise cut at every physical ordinary boundary leg.
The two nonempty portions in each axial panel are sewn in increasing panel
order on one side and decreasing order on the other. -/
namespace MuThree.Application.OrdinaryBoundary
open OrdinaryMixed OrdinaryConsecutive OrdinaryCutWindow OrdinaryDualRoutes
open StripAxial (Chart chartAt)

def block (ms:List Bool) (i:ℕ) (b:Bool) := (bank (chartAt ms i) b).map (fun j=>(i,j))
def first (ms:List Bool) (i:ℕ) (b:Bool) := (i,low (chartAt ms i) b)
def last (ms:List Bool) (i:ℕ) (b:Bool) := (i,high (chartAt ms i) b)

private theorem data (ms:List Bool) (i:ℕ) (b:Bool) : (block ms i b).head?=some (first ms i b) ∧
    (block ms i b).getLast?=some (last ms i b) := by
  let c:=chartAt ms i
  have ne:=((chart c).2.2.2.1 b).1
  have x := List.head?_eq_some_head ne
  have y := List.getLast?_eq_some_getLast ne
  change (List.map (fun j=>(i,j)) (bank c b)).head?=some (i,(bank c b).headD 0) ∧
    (List.map (fun j=>(i,j)) (bank c b)).getLast?=some (i,(bank c b).getLastD 0)
  simp only [List.head?_map,List.getLast?_map,List.headD_eq_head?_getD,List.getLastD_eq_getLast?,x,y,Option.map_some,Option.getD_some,true_and]

private theorem ordered_check (m:ℕ→ℕ→Bool) (xs:List ℕ) (ok:chain m xs=true) :
    List.Chain' (fun x y=>m x y=true) xs := by
  induction xs with
  | nil=>simp
  | cons a xs ih=>
    cases xs with
    | nil=>simp
    | cons b bs=>
      rw [chain,Bool.and_eq_true] at ok
      exact List.chain'_cons.mpr ⟨ok.1,ih ok.2⟩

private theorem ordered_block (ms:List Bool) (i:ℕ) (b:Bool) : List.Chain' (follows ms) (block ms i b) := by
  apply (List.chain'_map _).mpr
  exact (ordered_check _ _ (((chart _).2.2.2.1 b).2)).imp (fun j k h=>self_step ms i j k h)

def rim (ms:List Bool) (i:ℕ) : ℕ→List (ℕ×ℕ)
 | 0=>block ms i true++block ms i false
 | n+1=>block ms i true++rim ms (i+1) n++block ms i false

theorem endpoints (ms:List Bool) (i n:ℕ) :
    (rim ms i n).head?=some (first ms i true) ∧ (rim ms i n).getLast?=some (last ms i false) := by
  cases n <;> simp [rim,List.head?_append,List.getLast?_append,(data ms i true).1,(data ms i false).2]

private theorem connect {α:Type} {R:α→α→Prop} {xs ys:List α} {a b:α}
    (x:List.Chain' R xs) (y:List.Chain' R ys) (left:xs.getLast?=some a) (right:ys.head?=some b)
    (edge:R a b) : List.Chain' R (xs++ys) :=
  x.append y (by simpa only [left,right,Option.mem_some_iff,forall_eq'] using edge)

theorem ordered_rim (ms:List Bool) (i n:ℕ) (bound:i+n=ms.length) : List.Chain' (follows ms) (rim ms i n) := by
  induction n generalizing i with
  | zero=>
    have east:(chartAt ms i).east=none:=by change ms[i]?=none;exact List.getElem?_eq_none (by omega)
    exact connect (ordered_block _ _ true) (ordered_block _ _ false) (data _ _ _).2 (data _ _ _).1
      (self_step _ _ _ _ ((chart _).2.2.2.2.2 east))
  | succ n ih=>
    have step:=outer_steps ms i (by omega)
    have inner:=ih (i+1) (by omega)
    have ends:=endpoints ms (i+1) n
    have firstBank:=connect (ordered_block _ _ _) inner (data _ _ _).2 ends.1 step.1
    exact connect firstBank (ordered_block _ _ _) (by simp [List.getLast?_append,ends.2,last]) (data _ _ _).1 step.2

def positions (ms:List Bool) := rim ms 0 ms.length

theorem wraps (ms:List Bool) : follows ms (last ms 0 false) (first ms 0 true) := by
  have west:(chartAt ms 0).west=none:=rfl
  exact self_step _ _ _ _ ((chart _).2.2.2.2.1 west)

private theorem member_block (ms:List Bool) (i j t:ℕ) (b:Bool) :
    (j,t)∈block ms i b ↔ i=j ∧ t∈bank (chartAt ms j) b := by
  unfold block
  rw [List.mem_map]
  constructor
  · rintro ⟨u,hu,eq⟩;obtain ⟨rfl,rfl⟩:=Prod.mk.inj eq;exact ⟨rfl,hu⟩
  · rintro ⟨rfl,h⟩;exact ⟨t,h,rfl⟩

theorem member_rim (ms:List Bool) (i n j t:ℕ) :
    (j,t)∈rim ms i n ↔ i ≤ j ∧ j ≤ (i + n) ∧ t∈(bank (chartAt ms j) true++bank (chartAt ms j) false) := by
  induction n generalizing i with
  | zero=>
    simp only [rim,List.mem_append,member_block,Nat.add_zero]
    constructor
    · rintro (⟨rfl,h⟩|⟨rfl,h⟩) <;> simp_all
    · rintro ⟨l,r,h⟩
      have eq:i=j:=by omega
      rcases h with h|h
      · exact Or.inl ⟨eq,h⟩
      · exact Or.inr ⟨eq,h⟩
  | succ n ih=>
    simp only [rim,List.mem_append,member_block,ih]
    constructor
    · rintro ((⟨rfl,h⟩|⟨lb,ub,h⟩)|⟨rfl,h⟩) <;> (first | exact ⟨by omega,by omega,Or.inl h⟩ | exact ⟨by omega,by omega,h⟩ | exact ⟨by omega,by omega,Or.inr h⟩)
    · rintro ⟨lo,hi,h⟩
      by_cases eq:i=j
      · rcases h with h|h <;> simp_all
      · exact Or.inl (Or.inr ⟨by omega,by omega,h⟩)

private theorem disjoint_rim (ms:List Bool) (i n:ℕ) (b:Bool) {p q:ℕ×ℕ}
    (hp:p∈block ms i b) (hq:q∈rim ms (i+1) n) : p≠q := by
  rintro rfl
  rcases p with ⟨j,t⟩
  have a:=(member_block _ _ _ _ _).mp hp
  have c:=(member_rim _ _ _ _ _).mp hq
  omega

private theorem no_duplicates (ms:List Bool) (i n:ℕ) : (rim ms i n).Nodup := by
  have pair (k:ℕ) : (block ms k true++block ms k false).Nodup := by
    rw [block,block,←List.map_append]
    exact List.Pairwise.map _ (fun a b (h:a≠b) eq=>h (congrArg Prod.snd eq)) (chart _).1
  induction n generalizing i with
  | zero=>exact pair _
  | succ n ih=>
    obtain ⟨north,south,sep⟩:=List.nodup_append.mp (pair i)
    rw [rim,List.nodup_append,List.nodup_append]
    refine ⟨⟨north,ih _,fun _ a _ b=>disjoint_rim _ _ _ _ a b⟩,south,?_⟩
    intro p hp q hq
    rcases List.mem_append.mp hp with old|mid
    · exact sep _ old _ hq
    · exact Ne.symm (disjoint_rim _ _ _ _ hq mid)

private theorem local_count (c:Chart) : (bank c true).length+(bank c false).length =
    6+(if c.west=none then 2 else 0)+(if c.east=none then 4 else 0) := by
  obtain ⟨w,e⟩:=c;cases w with
  | none=>cases e with | none=>rfl | some b=>cases b <;> rfl
  | some a=>cases a <;> cases e with | none=>rfl | some b=>cases b <;> rfl

theorem rim_length (ms:List Bool) (i n:ℕ) (bound:i+n=ms.length) :
    (rim ms i n).length=6*(n+1)+(if i=0 then 2 else 0)+4 := by
  have count (ii:ℕ) (hi:ii≤ms.length) : (block ms ii true).length+(block ms ii false).length=
      6+(if ii=0 then 2 else 0)+(if ii=ms.length then 4 else 0) := by
    obtain ⟨l,r⟩:=StripAxial.slot_status ms ii hi
    have e:=local_count (chartAt ms ii)
    simp only [block,List.length_map]
    cases c:chartAt ms ii with | mk w x=>
      rw [c] at l r e;cases w <;> cases x <;> simp_all <;> (repeat' split) <;> omega
  induction n generalizing i with
  | zero=>
    rw [rim,List.length_append,count _ (by omega),if_pos (by omega : i=ms.length)]
  | succ n ih=>
    have small:=count i (by omega)
    rw [if_neg (by omega : i≠ms.length)] at small
    rw [rim,List.length_append,List.length_append,ih (i+1) (by omega),if_neg (by omega : i+1≠0)]
    omega

end MuThree.Application.OrdinaryBoundary

namespace MuThree.Application.OrdinaryBoundary
open OrdinaryMixed OrdinaryConsecutive OrdinaryCutWindow OrdinaryDualRoutes
open StripAxial (chartAt)

theorem size (ms:List Bool) : (positions ms).length=legs ms := by
  have eq:=rim_length ms 0 ms.length (by omega)
  unfold positions legs arcs;rw [eq];simp;omega

def key {ms:List Bool} (s:Sector ms) := (s.val.place,s.val.index)

def interpret (ms:List Bool) (p:ℕ×ℕ) (hp:p∈positions ms) : Sector ms :=
  let data:=(member_rim ms 0 ms.length p.1 p.2).mp hp
  let ray:=(chart (chartAt ms p.1)).2.2.1 p.2 data.2.2
  ⟨⟨p.1,p.2,by have:=data.2.1;omega,ray.1,ray.2.1⟩,ray.2.2⟩

theorem interpret_key (ms:List Bool) (p:ℕ×ℕ) (hp:p∈positions ms) : key (interpret ms p hp)=p := by cases p;rfl

theorem key_inj {ms:List Bool} {x y:Sector ms} (eq:key x=key y) : x=y := by
  apply Subtype.ext
  exact Dart.ext (congrArg Prod.fst eq) (congrArg Prod.snd eq)

theorem key_mem {ms:List Bool} (a:Sector ms) : key a∈positions ms := by
  apply (member_rim ms 0 ms.length a.val.place a.val.index).mpr
  exact ⟨Nat.zero_le _,by simpa using a.val.present,((chart (chartAt ms _)).2.1 ⟨_,a.val.valid⟩ a.val.body).mpr a.property⟩

def enumerate (ms:List Bool) (x:Fin (positions ms).length) := interpret ms ((positions ms).get x) (List.get_mem _ _)

theorem enumerate_key (ms:List Bool) (x:Fin (positions ms).length) :
    key (enumerate ms x)=(positions ms).get x := interpret_key ms _ _

noncomputable def ordinal (ms:List Bool) : Fin (positions ms).length ≃ Sector ms :=
  Equiv.ofBijective (enumerate ms) ⟨by
    intro a b eq
    apply List.nodup_iff_injective_get.mp (no_duplicates ms 0 ms.length)
    simpa only [enumerate_key] using congrArg key eq,
    fun s=>by
      obtain ⟨i,eq⟩:=List.get_of_mem (key_mem s)
      exact ⟨i,key_inj ((enumerate_key ms i).trans eq)⟩⟩

private theorem realization {ms:List Bool} (a b:Sector ms) (h:follows ms (key a) (key b)) :
    Read a.val b.val := h _ _ rfl rfl rfl rfl

private def index (ms:List Bool) (j:Index ms) : Fin (positions ms).length := Fin.cast (size ms).symm j

theorem clockwise_index (ms:List Bool) (j:Index ms) :
    Read (enumerate ms (index ms j)).val (enumerate ms (index ms (advance j))).val := by
  let xs:=positions ms
  have len:xs.length=legs ms:=size ms
  have pos:0<xs.length:=by rw [len];unfold legs;have:=positive (ms:=ms);omega
  have ne:xs≠[]:=List.ne_nil_of_length_pos pos
  apply realization
  rw [enumerate_key,enumerate_key]
  by_cases inside:j.val+1<legs ms
  · have step:=(List.chain'_iff_get.mp (ordered_rim ms 0 ms.length (by omega))) j.val (by change j.val<xs.length-1;omega)
    have next:(index ms (advance j)).val=j.val+1:=by simp [index,advance,inside]
    convert step using 2 <;> apply Fin.ext <;> first | exact next | rfl
  · have endpts:=endpoints ms 0 ms.length
    have first:xs.head ne=first ms 0 true:=Option.some.inj ((List.head?_eq_some_head ne).symm.trans endpts.1)
    have last:xs.getLast ne=last ms 0 false:=Option.some.inj ((List.getLast?_eq_some_getLast ne).symm.trans endpts.2)
    have bottom:(index ms j).val=xs.length-1:=by change j.val=xs.length-1;have:=j.isLt;omega
    have next:(index ms (advance j)).val=0:=by simp [index,advance,inside]
    have endValue:xs.get (index ms j)=xs.getLast ne:=by
      rw [List.getLast_eq_getElem];apply congrArg xs.get;exact Fin.ext bottom
    have startValue:xs.get (index ms (advance j))=xs.head ne:=by
      rw [List.head_eq_getElem];apply congrArg xs.get;exact Fin.ext next
    change follows ms (xs.get _) (xs.get _)
    rw [endValue,startValue,first,last];exact wraps ms

/-- An inhabited physical boundary cycle, including the one-flower marking. -/
noncomputable def canonical (ms:List Bool) : Cut ms where
  order := (finCongr (size ms).symm).trans (ordinal ms)
  clockwise j := clockwise_index ms j

end MuThree.Application.OrdinaryBoundary

namespace MuThree.Application.OrdinaryBoundary
open OrdinaryCutWindow OrdinaryDualRoutes
private instance (ms:List Bool) : NeZero (legs ms) := ⟨by unfold legs;have:=positive (ms:=ms);omega⟩

private theorem successor {ms:List Bool} (j:Index ms) : advance j=j+1 := by
  have sz:1<legs ms:=by unfold legs;have:=positive (ms:=ms);omega
  apply Fin.ext
  change _=(j.val+(1:Index ms).val)%legs ms
  rw [show (1:Index ms).val=1 from Nat.mod_eq_of_lt sz]
  unfold advance;split
  next h=>exact (Nat.mod_eq_of_lt h).symm
  next h=>have endAt:j.val+1=legs ms:=by have:=j.isLt;omega
          simp [endAt]

/-- Re-rooting the actual cyclic face walk makes any given physical grey
leg its first one. Both sheet orientations use this same leg order. -/
noncomputable def starting {ms:List Bool} (s:Sector ms) : Cut ms where
  order := (Equiv.addRight ((canonical ms).order.symm s)).trans (canonical ms).order
  clockwise j := by
    let c:=canonical ms;let t:=c.order.symm s
    have p:=c.clockwise (j+t)
    change OrdinaryCutWindow.Read (c.order (j+t)).val (c.order (advance j+t)).val
    change OrdinaryCutWindow.Read (c.order (j+t)).val (c.order (advance (j+t))).val at p
    simpa only [successor,add_right_comm] using p

theorem starts_at {ms:List Bool} (s:Sector ms) : (starting s).order 0=s := by
  change (canonical ms).order (0+(canonical ms).order.symm s)=s
  simp

end MuThree.Application.OrdinaryBoundary
