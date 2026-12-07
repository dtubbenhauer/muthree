import MuThree.OrdinaryAxialIncidence
import MuThree.RedPigmentMovie

/-! Finite coordinates for the entire induced red graph of an ordinary
chain. Its vertices name the actual selected axial tiles; the edges
are the five kinds of common sides identified in OrdinaryAxialGraph.
The incidence count below uses both signed ends of every physical bond. -/
namespace MuThree.Ladder.Axial.Indexed
open MuThree.RedGrading
abbrev V (n:Nat) := Fin (4*n+2)
abbrev E (n:Nat) := Fin (5*n+1)

def vertex (n:Nat) (u:V n) : Place :=
  let j: Int:=u.val
  if j≤n then .top j else if j≤2*(n:Int)+1 then .bottom (j-n-1)
  else if j≤3*(n:Int)+1 then .upper (j-2*n-2) else .lower (j-3*n-2)
def bond (n:Nat) (u:E n) : Edge :=
  let j:Int:=u.val
  if j≤n then .rung j else if j≤2*(n:Int) then .topIn (j-n-1)
  else if j≤3*(n:Int) then .topOut (j-2*n-1) else if j≤4*(n:Int) then .bottomIn (j-3*n-1) else .bottomOut (j-4*n-1)

def vnum (n:Nat) : Place→Int
  | .top c=>c | .bottom c=>c+n+1 | .upper i=>i+2*n+2 | .lower i=>i+3*n+2
def enum (n:Nat) : Edge→Int
  | .rung c=>c | .topIn i=>i+n+1 | .topOut i=>i+2*n+1 | .bottomIn i=>i+3*n+1 | .bottomOut i=>i+4*n+1

theorem vvalid (n) (i:V n) : Valid n (vertex n i) := by
  have := i.isLt;unfold vertex;dsimp only;(repeat' split) <;> simp [Valid] <;> omega
theorem evalid (n) (i:E n) : edgeValid n (bond n i) := by
  have := i.isLt;unfold bond;dsimp only;(repeat' split) <;> simp [edgeValid] <;> omega

def vind (n) (v:Place) (h:Valid n v) : V n := ⟨(vnum n v).toNat,by
  cases v <;> simp [Valid] at h <;> simp [vnum] <;> omega⟩
def eind (n) (e:Edge) (h:edgeValid n e) : E n := ⟨(enum n e).toNat,by
  cases e <;> simp [edgeValid] at h <;> simp [enum] <;> omega⟩

theorem v_inv (n) (p:Place) (v:Valid n p) : vertex n (vind n p v)=p := by
  cases p <;> simp [Valid] at v <;> simp [vertex,vind,vnum] <;> (repeat' split) <;> simp_all <;> omega
theorem e_inv (n) (e:Edge) (v:edgeValid n e) : bond n (eind n e v)=e := by
  cases e <;> simp [edgeValid] at v <;> simp [bond,eind,enum] <;> (repeat' split) <;> simp_all <;> omega
theorem v_ret (n) (i:V n) : vind n (vertex n i) (vvalid n i)=i := by
  apply Fin.ext;unfold vind vertex;dsimp only;(repeat' split) <;> simp [vnum] <;> omega
theorem e_ret (n) (i:E n) : eind n (bond n i) (evalid n i)=i := by
  apply Fin.ext;unfold eind bond;dsimp only;(repeat' split) <;> simp [enum] <;> omega

theorem halves {n:Nat} (e:Edge) (h:edgeValid n e) : Valid n (ends e).1 ∧ Valid n (ends e).2 := by
  cases e <;> simp [edgeValid] at h <;> simp [ends,Valid] <;> omega

def indices (n) (e:E n) : V n×V n :=
  let p:=ends (bond n e);let h:=halves _ (evalid n e);(vind n p.1 h.1,vind n p.2 h.2)
def marked (ms:List Bool) : Place→Bool
  | .top c=>if 0<c then ms[(c-1).toNat]?.getD false else false
  | .bottom c=>if 0<c then (ms[(c-1).toNat]?.map (!·)).getD false else false
  | _ => false
def perimeter (ms:List Bool) (p:Place) := if marked ms p then 4 else 3

def graph (ms:List Bool) : RedGrading.Graph where
  v:=4*(ms.length+1)+2
  e:=5*(ms.length+1)+1
  ends:=indices _
  half i:=perimeter ms (vertex _ i)

theorem mirrored (n) (e:E n) :
    (vertex n (indices n e).1,vertex n (indices n e).2)=ends (bond n e) := by
  simp [indices,v_inv]

def arrow {n} (f:Edge→Bool) (e:E n) := f (bond n e)

def arms (n:Nat) := ((List.finRange (5*n+1)).map fun i => (bond n i,true))++
  ((List.finRange (5*n+1)).map fun i => (bond n i,false))

private theorem range_mem (i:Fin k) : i∈List.finRange k := List.mem_ofFn.mpr ⟨i,rfl⟩
private theorem range_nd (k) : (List.finRange k).Nodup := by
  apply List.pairwise_iff_getElem.mpr;intro a b ha hb ab;simp [Fin.ext_iff];omega

theorem arms_unique (n) : (arms n).Nodup := by
  have inj {a b:E n} (h:bond n a=bond n b) : a=b := by
    calc a=eind n (bond n a) (evalid n a):=(e_ret n a).symm
         _=eind n (bond n b) (evalid n b):=by apply Fin.ext;change (enum n (bond n a)).toNat=(enum n (bond n b)).toNat;rw [h]
         _=b:=e_ret n b
  apply List.nodup_append.mpr
  refine ⟨List.pairwise_map.mpr ((range_nd _).imp (fun ne eq=>ne (inj (congrArg Prod.fst eq)))),
    List.pairwise_map.mpr ((range_nd _).imp (fun ne eq=>ne (inj (congrArg Prod.fst eq)))),?_⟩
  rintro _ h _ k eq;obtain ⟨i,_,rfl⟩:=List.mem_map.mp h;obtain ⟨j,_,rfl⟩:=List.mem_map.mp k;exact Bool.noConfusion (congrArg Prod.snd eq)

theorem arms_mem (n) (s:Step) : s∈arms n ↔ edgeValid n s.1 := by
  obtain ⟨e,b⟩:=s;constructor
  · intro h;rcases List.mem_append.mp h with h|h <;> obtain ⟨i,_,eq⟩:=List.mem_map.mp h <;> exact (congrArg Prod.fst eq) ▸ evalid n i
  · intro he
    cases b
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨eind n e he,range_mem _,congrArg (·,false) (e_inv n e he)⟩)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨eind n e he,range_mem _,congrArg (·,true) (e_inv n e he)⟩)

theorem arms_at (n:Nat) (p:Place) (vp:Valid n p) :
    ((arms n).filter (fun s=>decide ((directed s).1=p))).Perm (incident n p) := by
  apply List.perm_iff_count.mpr;intro s
  rw [List.Nodup.count ((arms_unique _).filter _),(incidence_unique _ _).count]
  have m:(s∈((arms n).filter (fun s=>decide ((directed s).1=p)))) ↔ s∈incident n p := by
    rw [List.mem_filter,arms_mem,incidence_all _ vp];simp
  simp only [m]

end MuThree.Ladder.Axial.Indexed
