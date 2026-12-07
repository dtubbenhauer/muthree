import MuThree.BinaryGeometryTraversal

/-! Recovery of the raw numbered web edges from the port and internal
edge directions of the caps and insertions. At an addition the lower edge
is owned by the preceding rung or left cap and crosses the ear unbroken. -/
namespace MuThree.BinaryGeometry.Fields
open BinaryRail MuThree.BinaryGeometry.Cells MuThree.BinaryGeometry.Numbering
open MuThree.BinaryGeometry.Incidence MuThree.BinaryGeometry.Fitting
open MuThree.BinaryGeometry.Schedule MuThree.BinaryGeometry.Pieces MuThree.BinaryGeometry.Traversal

@[ext] structure Field where
  ports : Ports
  bits : Nat

structure Records where
  left : Field
  right : Field
  atTag : Tag → Field

def record (p : Layout) (a : Arrows) : Records :=
  ⟨⟨port a 0 0,code a (capNames p false)⟩,⟨lastPort p a,code a (capNames p true)⟩,
   fun t => ⟨after a t,code a (innerNames t)⟩⟩

def opening (d : Records) : Nat → Ports
  | 0 => d.left.ports
  | j+1 => (d.atTag (.D j)).ports

def write (p : Layout) (d : Records) : Arrows
  | .chord (.rung 0) => d.left.bits.testBit 0
  | .chord (.rung (j+1)) => if j+1=p.gaps then d.right.bits.testBit 0 else (d.atTag (.D j)).bits.testBit 2
  | .chord (.ear j k) => (d.atTag (.A j k)).bits.testBit 0
  | .free (.cap false k) => d.left.bits.testBit (k+1)
  | .free (.cap true k) => d.right.bits.testBit (k+1)
  | .free (.ear j t k) => (d.atTag (.A j t)).bits.testBit (k+1)
  | .free (.top j 0) => (opening d j).top
  | .free (.top j (t+1)) => (d.atTag (.A j t)).ports.top
  | .free (.bottom j false) => (opening d j).bottom
  | .free (.topEnd j) => if j+1=p.gaps then d.right.ports.top else (d.atTag (.D j)).bits.testBit 0
  | .free (.bottom j true) => if j+1=p.gaps then d.right.ports.bottom else (d.atTag (.D j)).bits.testBit 1

private theorem path_index {k : Nat} (hk : k<5) : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega

theorem write_record (p : Layout) (a : Arrows) (n : Name) (hv : nameValid p n) :
    write p (record p a) n=a n := by
  cases n with
  | free k =>
    cases k with
    | cap r k =>
      rcases path_index hv with rfl|rfl|rfl|rfl|rfl <;> cases r <;>
        simp [write,record,code,capNames,-Nat.testBit_zero]
    | ear j t k =>
      rcases path_index hv.2.2 with rfl|rfl|rfl|rfl|rfl <;>
        simp [write,record,code,innerNames,-Nat.testBit_zero]
    | top j k => cases k with | zero => cases j <;> rfl | succ => rfl
    | bottom j r =>
      cases r with
      | false => cases j <;> rfl
      | true =>
        by_cases eq : j+1=p.gaps
        · simp [write,eq,record,lastPort,show p.gaps-1=j by omega]
        · simp [write,eq,record,code,innerNames,-Nat.testBit_zero]
    | topEnd j =>
      by_cases eq : j+1=p.gaps
      · simp [write,eq,record,lastPort,show p.gaps-1=j by omega]
      · simp [write,eq,record,code,innerNames,-Nat.testBit_zero]
  | chord j =>
    cases j with
    | ear j t => simp [write,record,code,innerNames,-Nat.testBit_zero]
    | rung j =>
      cases j with
      | zero => simp [write,record,code,capNames,-Nat.testBit_zero]
      | succ j => by_cases eq : j+1=p.gaps <;> simp [write,eq,record,code,innerNames,capNames,-Nat.testBit_zero]

theorem six (c : Nat) (hc : c<64) :
    pack [c.testBit 0,c.testBit 1,c.testBit 2,c.testBit 3,c.testBit 4,c.testBit 5] = c := by
  exact (by decide : ∀ x : Fin 64, pack [x.val.testBit 0,x.val.testBit 1,x.val.testBit 2,
    x.val.testBit 3,x.val.testBit 4,x.val.testBit 5]=x.val) ⟨c,hc⟩

theorem three (c : Nat) (hc : c<8) : pack [c.testBit 0,c.testBit 1,c.testBit 2] = c := by
  exact (by decide : ∀ x : Fin 8, pack [x.val.testBit 0,x.val.testBit 1,x.val.testBit 2]=x.val) ⟨c,hc⟩

theorem left_write (p : Layout) (d : Records) (small : d.left.bits<64) :
    (record p (write p d)).left=d.left := by
  exact Field.ext (by rfl) (six _ small)

theorem right_write (p : Layout) (d : Records) (small : d.right.bits<64) :
    (record p (write p d)).right=d.right := by
  apply Field.ext
  · have eq : p.gaps-1+1=p.gaps := by have := p.nonempty; omega
    simp [record,lastPort,write,eq]
  · have recover := six _ small
    cases eq : p.gaps with
    | zero => have := p.nonempty; omega
    | succ j => simpa [record,code,capNames,write,eq] using recover

theorem inner_bits (p : Layout) (d : Records) (t : Tag) (valid : validTag p t)
    (small : (d.atTag t).bits < (match t.move with | .A => 64 | .D => 8)) :
    ((record p (write p d)).atTag t).bits=(d.atTag t).bits := by
  cases t with
  | A j t => exact six _ small
  | D j =>
    change j+1<p.gaps at valid
    simpa [record,code,innerNames,write,show j+1≠p.gaps by omega] using three _ small

theorem double_ports (p : Layout) (d : Records) (j : Nat) :
    after (write p d) (.D j)=(d.atTag (.D j)).ports := rfl

theorem ear_top (p : Layout) (d : Records) (j t : Nat) :
    (after (write p d) (.A j t)).top=(d.atTag (.A j t)).ports.top := rfl

end MuThree.BinaryGeometry.Fields
