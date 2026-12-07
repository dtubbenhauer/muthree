import MuThree.OrdinaryRedIndices
namespace MuThree.Ladder.Axial.Indexed
open RedGrading
open MuThree.Ladder.Graph (bit)

private theorem veq {n} {p:Place} (v:Valid n p) (i:V n) :
    (vind n p v).val=i.val ↔ p=vertex n i := by
  constructor
  · intro h;simpa only [v_inv] using congrArg (vertex n) (Fin.ext h)
  · rintro rfl;exact congrArg Fin.val (v_ret n i)

private theorem piece {n:Nat} (p:Place) (f:Edge→Bool) (xs:List (E n)) (i:V n) (pval:vertex n i=p) :
    (xs.map (fun j=>if f (bond n j) then (indices n j).1.val else (indices n j).2.val)).count i.val =
    ((xs.map (fun j=>let e:=bond n j; if (ends e).1=p then bit (adjusted f (e,true)) else 0)).sum)+
    ((xs.map (fun j=>let e:=bond n j; if (ends e).2=p then bit (adjusted f (e,false)) else 0)).sum) := by
  induction xs with
  | nil=>rfl
  | cons e xs ih=>
    have a: (indices n e).1.val=i.val ↔ (ends (bond n e)).1=p:=by simp only [indices,veq,pval]
    have b: (indices n e).2.val=i.val ↔ (ends (bond n e)).2=p:=by simp only [indices,veq,pval]
    simp only [List.map_cons,List.sum_cons,List.count_cons,ih,beq_iff_eq]
    cases h:f (bond n e) <;> simp only [h,adjusted,Bool.false_eq_true,Bool.true_eq_false,beq_self_eq_true,
      Bool.false_beq,Bool.true_beq,bit,Bool.not_true,Bool.not_false,if_true,if_false] <;>
      by_cases l:(ends (bond n e)).1=p <;> by_cases k:(ends (bond n e)).2=p <;> simp_all [bit] <;> omega

private theorem filtered (p:Place) (f:Edge→Bool) (xs:List Step) :
    ((xs.filter (fun s=>decide ((directed s).1=p))).map (fun s=>bit (adjusted f s))).sum=
    (xs.map (fun s=>if (directed s).1=p then bit (adjusted f s) else 0)).sum := by
  induction xs with | nil=>rfl | cons s xs ih=>by_cases atp:(directed s).1=p <;> simp [atp,ih]

/-- The number of outgoing physical red edges equals the local axial count,
for any orientation, including the nonfitting terms in Robert's expansion. -/
theorem out_count (ms:List Bool) (f:Edge→Bool) (i:V (ms.length+1)) :
    out (graph ms) (arrow f) i=outDegree (ms.length+1:Nat) f (vertex _ i) := by
  let n:=ms.length+1
  let p:=vertex n i
  let xs:=List.finRange (5*n+1)
  have perm:=(arms_at n p (vvalid n i)).map (fun s=>bit (adjusted f s))
  have h:=piece p f xs i rfl
  change _=((incident n p).map (fun s=>bit (adjusted f s))).sum
  have ps {as bs:List Nat} (hp:as.Perm bs) : as.sum=bs.sum := by
    induction hp with
    | nil=>rfl
    | cons x _ ih=>simp [ih]
    | swap x y xs=>simp;omega
    | trans _ _ a b=>exact a.trans b
  rw [←ps perm,filtered]
  have app (xs ys:List Nat) : (xs++ys).sum=xs.sum+ys.sum:=by
    induction xs with | nil=>simp | cons x xs ih=>simp [ih,Nat.add_assoc]
  simpa only [arms,List.map_append,app,List.map_map,Function.comp_def,directed,if_true,if_false,Bool.false_eq_true,Prod.fst_swap] using h

private theorem complementary (xs:List Step) : ((xs.map (fun s=>bit (adjusted (fun _=>true) s))).sum)+
    ((xs.map (fun s=>bit (adjusted (fun _=>false) s))).sum)=xs.length := by
  induction xs with
  | nil=>rfl
  | cons s xs ih=>cases s with | mk e d=>cases d <;> simp [adjusted,bit] at * <;> omega

theorem degree_count (ms:List Bool) (i:V (ms.length+1)) :
    degree (graph ms) i=(incident (ms.length+1:Nat) (vertex _ i)).length := by
  have both:degree (graph ms) i=out (graph ms) (arrow (fun _=>true)) i+out (graph ms) (arrow (fun _=>false)) i:=by
    simp [degree,tips,out,sources,arrow]
  rw [both,out_count,out_count];exact complementary _

def color : Place→Bool | .top _ | .lower _=>false | .bottom _ | .upper _=>true

theorem opposite (ms:List Bool) (e:E (ms.length+1)) :
    color (vertex _ (indices _ e).1)≠color (vertex _ (indices _ e).2) := by
  simp only [indices,v_inv];cases bond (ms.length+1) e <;> simp [ends,color]

def circulating (ms:List Bool) (reverse:Bool) : Edge→Bool
  | .rung c => if c=0 then reverse else if c=ms.length+1 then !reverse else marked ms (.top c)
  | .topIn _ | .topOut _ => !reverse
  | .bottomIn _ | .bottomOut _ => reverse

theorem mark_end (ms:List Bool) :
    marked ms (.top (ms.length+1))=false ∧ marked ms (.bottom (ms.length+1))=false := by
  simp [marked,show 0<(ms.length:Int)+1 by omega]

private theorem mark_internal (ms:List Bool) (c:Int) (pos:0<c) (endp:c<ms.length+1) :
    ∃b,marked ms (.top c)=b ∧ marked ms (.bottom c)=!b := by
  have atc:(c-1).toNat<ms.length:=by omega
  exact ⟨ms[(c-1).toNat],by simp only [marked,if_pos pos,List.getElem?_eq_getElem atc,Option.getD_some,Option.map_some],by simp only [marked,if_pos pos,List.getElem?_eq_getElem atc,Option.getD_some,Option.map_some]⟩

theorem circulate (ms:List Bool) (rev:Bool) (p:Place) (vp:Valid (ms.length+1) p) :
    (outDegree (ms.length+1:Nat) (circulating ms rev) p:Int)=perimeter ms p-2 := by
  cases p with
  | upper i | lower i=>cases rev <;> rfl
  | top c | bottom c=>
    have h:0≤c ∧ c≤(ms.length:Int)+1:=by simpa [Valid] using vp
    by_cases z:c=0
    · subst c;cases rev <;> simp [outDegree,incident,adjusted,circulating,perimeter,marked,bit]
    by_cases last:c=(ms.length:Int)+1
    · subst c;have m:=mark_end ms;cases rev <;> simp [outDegree,incident,adjusted,circulating,perimeter,m,bit,
        show (ms.length:Int)+1≠0 by omega,show 0<(ms.length:Int)+1 by omega]
    have lo:0<c:=by omega
    have hi:c<(ms.length:Int)+1:=by omega
    obtain ⟨b,top,btm⟩:=mark_internal ms c lo hi
    cases b <;> cases rev <;> simp [outDegree,incident,adjusted,circulating,perimeter,lo,hi,z,last,top,btm,bit]

theorem levels_zero (ms:List Bool) (rev:Bool) (i:V (ms.length+1)) :
    level (graph ms) (arrow (circulating ms rev)) i=0 := by
  unfold level;rw [out_count];have h:=circulate ms rev (vertex _ i) (vvalid _ i)
  change 2-(perimeter ms (vertex _ i):Int)+_=0;omega

theorem fits (ms:List Bool) (rev:Bool) :
    fitting (graph ms) (arrow (circulating ms rev))=true ∧ total (graph ms) (arrow (circulating ms rev))=0 := by
  constructor
  · apply List.all_eq_true.mpr;intro i _;simp [levels_zero]
  · have hz:level (graph ms) (arrow (circulating ms rev))=(fun _=>0):=funext (levels_zero ms rev)
    unfold total;rw [hz]
    generalize List.finRange (graph ms).v=xs
    induction xs <;> simp_all

end MuThree.Ladder.Axial.Indexed
