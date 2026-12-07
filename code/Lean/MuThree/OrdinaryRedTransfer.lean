import MuThree.OrdinaryRedDrawing
import MuThree.OrdinaryShortChains

/-! Identify the complete Robert orientation sum on the physical red
contacts with the contracted ordinary ladder transfer. No fitting
assignment is supplied or removed by the comparison of the two rosters. -/
namespace MuThree.Ladder.Axial.Indexed
open RedGrading
open MuThree.Ladder.Graph (bit topQuota bottomQuota)

def target (ms:List Bool) (p:Place) := if marked ms p then 2 else 1

theorem levels_iff (ms:List Bool) (f:Edge→Bool) :
    fitting (graph ms) (arrow f)=true ↔ ∀p,Valid (ms.length+1) p → outDegree (ms.length+1:Nat) f p=target ms p := by
  rw [fitting_iff_zero _ (drawing ms).exact]
  have each (i:V (ms.length+1)) : level (graph ms) (arrow f) i=0 ↔
      outDegree (ms.length+1:Nat) f (vertex _ i)=target ms (vertex _ i) := by
    unfold level;rw [out_count]
    change 2-(perimeter ms (vertex _ i):Int)+_=0 ↔ _
    unfold target perimeter;cases marked ms (vertex _ i) <;> simp <;> omega
  refine ⟨fun h p valid=>?_,fun h i=>(each i).mpr (h _ (vvalid _ i))⟩
  simpa only [v_inv] using (each (vind _ p valid)).mp (h _)

def clauses (f:Edge→Bool) (c:Int) : List Bool→Prop
  | []=>True | b::ms=>quota f c b ∧ clauses f (c+1) ms

private theorem tail_clauses (f:Edge→Bool) (c:Int) (ms:List Bool) (b:Bool) :
    clauses f c (ms++[b]) ↔ checks f c ms b := by
  induction ms generalizing c with
  | nil=>simp [clauses,checks]
  | cons a ms ih=>simp [clauses,checks,ih]

private theorem all_clauses (f:Edge→Bool) (c:Int) (ms:List Bool) :
    clauses f c ms ↔ ∀j (hj:j<ms.length), quota f (c+j) (ms.get ⟨j,hj⟩) := by
  induction ms generalizing c with
  | nil=>simp [clauses]
  | cons b ms ih=>
    rw [clauses,ih]
    constructor
    · rintro ⟨first,rest⟩ j valid
      cases j with
      | zero=>simpa using first
      | succ j=>simpa only [List.getElem_cons_succ,Int.natCast_succ,Int.add_left_comm,Int.add_assoc,Int.add_comm] using rest j (by simpa using valid)
    · intro h;refine ⟨by simpa using h 0 (by simp),fun j hj=>?_⟩
      simpa only [List.getElem_cons_succ,Int.natCast_succ,Int.add_left_comm,Int.add_assoc,Int.add_comm] using h (j+1) (by simpa using hj)

private theorem joins (l r:Bool) (ds:List Bool) (f:Edge→Bool) :
    trivalent f l ds r ↔ ∀j (hj:j<(l::(ds++[r])).length),quota f (1+j) ((l::(ds++[r])).get ⟨j,hj⟩) := by
  rw [←all_clauses];simp [trivalent,clauses,tail_clauses]

private theorem roots (ms:List Bool) (j:Nat) (valid:j<ms.length) :
    target ms (.top (1+j))=topQuota ms[j] ∧ target ms (.bottom (1+j))=bottomQuota ms[j] := by
  have k:((1+(j:Int))-1).toNat=j:=by omega
  have pos:0<1+(j:Int):=by omega
  simp only [target,marked,if_pos pos,k,List.getElem?_eq_getElem valid,Option.map_some,Option.getD_some]
  cases ms[j] <;> decide

private theorem fit_clauses (ms:List Bool) (f:Edge→Bool) :
    (∀p,Valid (ms.length+1) p → outDegree (ms.length+1:Nat) f p=target ms p) ↔
    Units (ms.length+1:Nat) f ∧ ∀j (hj:j<ms.length),quota f (1+j) (ms.get ⟨j,hj⟩) := by
  let n:=ms.length+1
  have tz:target ms (.top 0)=1 ∧ target ms (.bottom 0)=1:=by simp [target,marked]
  have tn:target ms (.top n)=1 ∧ target ms (.bottom n)=1:=by
    have m:=mark_end ms;simp [target,n,m]
  have inner (j:Nat) (h:j<ms.length) : 0<1+(j:Int) ∧ 1+(j:Int)<(n:Int):=by dsimp [n];omega
  constructor
  · intro all;refine ⟨⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩,?_⟩
    · exact (all (.top 0) (by simp [Valid];omega)).trans tz.1
    · exact (all (.bottom 0) (by simp [Valid];omega)).trans tz.2
    · exact (all (.top n) (by simp [Valid,n];omega)).trans tn.1
    · exact (all (.bottom n) (by simp [Valid,n];omega)).trans tn.2
    · intro i lo hi;exact ⟨all (.upper i) ⟨lo,hi⟩,all (.lower i) ⟨lo,hi⟩⟩
    · intro j hj
      obtain ⟨lo,hi⟩:=inner j hj
      have vor:Valid n (.top (1+j)):=⟨by omega,by omega⟩
      have bor:Valid n (.bottom (1+j)):=⟨by omega,by omega⟩
      have pair:=join_degree n f (1+j) lo hi
      exact ⟨pair.1.symm.trans ((all _ vor).trans (roots ms j hj).1),pair.2.symm.trans ((all _ bor).trans (roots ms j hj).2)⟩
  · rintro ⟨⟨z,last,unit⟩,marked⟩ p vp
    cases p with
    | upper i=>exact (unit i vp.1 vp.2).1
    | lower i=>exact (unit i vp.1 vp.2).2
    | top c | bottom c=>
      have h:0≤c ∧ c≤(n:Int):=vp
      by_cases zc:c=0
      · subst c;first | exact z.1.trans tz.1.symm | exact z.2.trans tz.2.symm
      by_cases nc:c=(n:Int)
      · subst c;first | exact last.1.trans tn.1.symm | exact last.2.trans tn.2.symm
      let j:=(c-1).toNat
      have jh:j<ms.length:=by dsimp [j];dsimp [n] at h nc;omega
      have val:1+(j:Int)=c:=by dsimp [j];omega
      have pair:=join_degree n f c (by omega) (by omega)
      have quotas:=marked j jh
      have req:=roots ms j jh
      rw [val] at quotas req
      first | exact pair.1.trans (quotas.1.trans req.1.symm) | exact pair.2.trans (quotas.2.trans req.2.symm)

def actualArrows {n:Nat} (o:E n→Bool) : Arrows n := fun e=>o (eind n e.val e.property)

private theorem read_arrow {n} (o:E n→Bool) : arrow (extend (actualArrows o))=o := by
  funext e;simp [arrow,extend,actualArrows,evalid,e_ret]
private theorem read_actual {n} (o:Arrows n) : actualArrows (arrow (extend o))=o := by
  funext e;simp [actualArrows,arrow,e_inv,extend,e.property]

private def rename {k t:Nat} (h:k=t) (f:Arrows k) : Arrows t:=h ▸ f
private theorem renamed {k t:Nat} (h:k=t) (f:Arrows k) : extend (rename h f)=extend f:=by subst t;rfl
private theorem rename_inj {k t:Nat} (h:k=t) {f g:Arrows k} : rename h f=rename h g → f=g:=by subst t;exact id
private theorem rename_surj {k t:Nat} (h:k=t) (f:Arrows t) : ∃g,rename h g=f:=by subst t;exact ⟨f,rfl⟩

theorem ladder_count (l:Bool) (ds:List Bool) (r:Bool) :
    lambda (l::(ds++[r]))=value l ds r := by
  classical
  let ms:=l::(ds++[r])
  have n:ms.length+1=ds.length+3:=by simp [ms]
  let all:=(Affine.bitWords (graph ms).e).filter (fitting (graph ms))
  let list:=(all.map (actualArrows (n:=ms.length+1)))
  let filtered:=roster l ds r
  let change:Arrows (ms.length+1)→Arrows (ds.length+3):=rename n
  have tr (f:Arrows (ms.length+1)) : (∀p,Valid (ms.length+1) p → outDegree (ms.length+1:Nat) (extend f) p=target ms p) ↔
      change f∈filtered := by
    rw [fit_clauses,(Axial.degree_count l ds r).1]
    have same:extend (change f)=extend f:=renamed n f
    rw [same]
    exact and_congr (congrArg (fun k:Nat=>Units k (extend f)) n ▸ Iff.rfl) (joins l r ds (extend f)).symm
  have included (a:Arrows (ms.length+1)) : a∈list ↔ change a∈filtered := by
    rw [←tr,←levels_iff]
    constructor
    · rintro h;obtain ⟨o,ho,eq⟩:=List.mem_map.mp h
      rw [←eq,read_arrow];exact (List.mem_filter.mp ho).2
    · intro h;exact List.mem_map.mpr ⟨arrow (extend a),List.mem_filter.mpr ⟨OrdinaryPlanar.words_complete _,h⟩,read_actual a⟩
  have inj {a b:E (ms.length+1)→Bool} (h:actualArrows a=actualArrows b) : a=b:=by
    exact (read_arrow a).symm.trans ((congrArg (fun k=>arrow (n:=ms.length+1) (extend k)) h).trans (read_arrow b))
  have nd:list.Nodup:=List.pairwise_map.mpr ((List.filter_sublist.nodup (Affine.bitWords_nodup _)).imp (fun h eq=>h (inj eq)))
  have mapnd: (list.map change).Nodup:=List.pairwise_map.mpr (nd.imp (fun h eq=>h (rename_inj n eq)))
  have membership (b:Arrows (ds.length+3)) : b∈list.map change ↔ b∈filtered := by
    obtain ⟨a,rfl⟩:=rename_surj n b
    constructor
    · intro h;obtain ⟨c,hc,eq⟩:=List.mem_map.mp h;exact eq ▸ (included c).mp hc
    · intro h;exact List.mem_map.mpr ⟨a,(included a).mpr h,rfl⟩
  have llen: (list.map change).length=filtered.length:=Nat.le_antisymm
    (BinaryGeometry.Robert.length_subset _ _ mapnd (fun e=>(membership e).mp))
    (BinaryGeometry.Robert.length_subset _ _ (Axial.degree_count l ds r).2.1 (fun e=>(membership e).mpr))
  exact (by simpa [list,all,lambda] using llen : lambda ms=filtered.length).trans (Axial.degree_count l ds r).2.2

def marks : Marks→List Bool
  | .cycle=>[] | .theta b=>[b] | .ladder l ds r=>l::(ds++[r])

set_option maxRecDepth 50000 in
private theorem short : lambda []=2 ∧ lambda [false]=3 ∧ lambda [true]=3 := by native_decide

set_option maxRecDepth 10000 in
theorem transfer (M:Marks) : lambda (marks M)=scalar M ∧ (marks M).length+1=flowers M := by
  cases M with
  | cycle=>exact ⟨short.1,rfl⟩
  | theta b=>
    cases b
    · exact ⟨short.2.1,rfl⟩
    · exact ⟨short.2.2,rfl⟩
  | ladder l ds r=>exact ⟨ladder_count l ds r,by simp [marks,flowers]⟩

end MuThree.Ladder.Axial.Indexed
