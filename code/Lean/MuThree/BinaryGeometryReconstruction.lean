import MuThree.BinaryGeometryFields

/-! An assignment along the rail can be uniquely recovered as actual web
edge arrows. The lower side of a run is transported across every ear from
its last opening. This transport uses precisely the uninterrupted-wire
condition in the definition of a valid rail assignment. -/
namespace MuThree.BinaryGeometry.Reconstruction
open BinaryRail MuThree.BinaryGeometry.Cells MuThree.BinaryGeometry.Numbering
open MuThree.BinaryGeometry.Incidence MuThree.BinaryGeometry.Fitting
open MuThree.BinaryGeometry.Schedule MuThree.BinaryGeometry.Pieces MuThree.BinaryGeometry.Traversal
open MuThree.BinaryGeometry.Fields

def eval (d : Records) : (ts : List Tag) → Prefix (ts.map Tag.move)
  | [] => .left d.left.ports d.left.bits
  | t::ts => .add t.move (eval d ts) (d.atTag t).ports (d.atTag t).bits

theorem eval_record (p : Layout) (a : Arrows) (ts : List Tag) :
    eval (record p a) ts=readPrefix p a ts := by
  induction ts with | nil => rfl | cons t ts ih => rw [eval,readPrefix,ih]; rfl

theorem eval_eq (d e : Records) (ts : List Tag) :
    eval d ts=eval e ts ↔ d.left=e.left ∧ ∀ t∈ts, d.atTag t=e.atTag t := by
  induction ts with
  | nil => simp [eval,Field.ext_iff]
  | cons t ts ih =>
    rw [List.forall_mem_cons]
    constructor
    · intro h
      let parent : Prefix (t.move :: ts.map Tag.move) → Prefix (ts.map Tag.move)
        | .add _ r _ _ => r
      let bits : Prefix (t.move :: ts.map Tag.move) → Nat
        | .add _ _ _ c => c
      have rest := ih.mp (congrArg parent h)
      exact ⟨rest.1,Field.ext (congrArg Prefix.port h) (congrArg bits h),rest.2⟩
    · rintro ⟨left,current,rest⟩
      simp only [eval,ih.mpr ⟨left,rest⟩,current]

theorem represent (ts : List Tag) (nd : ts.Nodup) (r : Prefix (ts.map Tag.move)) (right : Field) :
    ∃ d : Records, eval d ts=r ∧ d.right=right := by
  induction ts with
  | nil =>
    obtain ⟨p,c⟩ := r
    exact ⟨⟨⟨p,c⟩,right,fun _ => ⟨p,c⟩⟩,rfl,rfl⟩
  | cons t ts ih =>
    cases r with
    | add _ prev q c =>
      obtain ⟨d,hd,hr⟩ := ih (List.nodup_cons.mp nd).2 prev
      let e : Records := { d with atTag := fun s => if s=t then ⟨q,c⟩ else d.atTag s }
      have tail : eval e ts=eval d ts := by
        refine (eval_eq e d ts).mpr ⟨rfl,?_⟩
        intro s hs
        have ne : s≠t := fun eq => (List.nodup_cons.mp nd).1 (eq ▸ hs)
        simp [e,ne]
      exact ⟨e,by simp [eval,tail,hd,e],hr⟩

theorem prefix_inverse (p : Layout) (d : Records) {ts : List Tag} {c : Cursor}
    (walk : Walk p (0,0) ts c) (tagsValid : ∀ t∈ts, validTag p t) (valid : (eval d ts).Valid) :
    readPrefix p (write p d) ts=eval d ts := by
  induction walk with
  | nil =>
    have eq := left_write p d valid
    rw [← eval_record,eval_eq]
    exact ⟨eq,by simp⟩
  | step t hw ih =>
    obtain ⟨prev,small,wire⟩ := valid
    have prior := ih (fun s hs => tagsValid s (by simp [hs])) prev
    have bits := inner_bits p d t (tagsValid t (by simp)) small
    have ports : after (write p d) t=(d.atTag t).ports := by
      cases t with
      | D j => rfl
      | A j k =>
        have same := wire rfl
        rw [←prior,read_port p (write p d) hw] at same
        have top := ear_top p d j k
        cases e : (d.atTag (.A j k)).ports with
        | mk u v =>
          rw [e] at top same
          change (port (write p d) j (k+1)).top = u at top
          change (port (write p d) j k).bottom = v at same
          exact Ports.mk.injEq _ _ _ _ |>.mpr ⟨top,same⟩
    simp only [readPrefix,eval,prior,ports]
    rw [show code (write p d) (innerNames t)=(d.atTag t).bits from bits]

end MuThree.BinaryGeometry.Reconstruction
