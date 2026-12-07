import MuThree.Prisms
import MuThree.BinaryGeometryPrismEvaluation

/-! The prism recurrence of §2D, pp. 10–11. Cut between consecutive
rungs. Two adjacent oppositely signed rung pieces contain the side
square. Its two smoothings are the straight pair and the cup-cap pair.
One rung followed by a cup contains a digon. The two local relations
below are Kuperberg's square and digon relations on these single disks.
The code derives the recurrence and the all-length monicity from them. -/
namespace MuThree.PrismRungs
open WebMu WebMu.Laurent MuThree.Prisms

structure Spider where
  Obj : Type
  Hom : Obj → Obj → Type
  x : Obj
  y : Obj
  vacuum : Obj
  id (a : Obj) : Hom a a
  comp : Hom b c → Hom a b → Hom a c
  assoc (h : Hom c d) (g : Hom b c) (f : Hom a b) :
    comp (comp h g) f=comp h (comp g f)
  comp_id (f : Hom a b) : comp f (id a)=f
  id_comp (f : Hom a b) : comp (id b) f=f
  plus : Hom a b → Hom a b → Hom a b
  twice : Hom a b → Hom a b
  add_right (f : Hom a b) (g h : Hom c a) : comp f (plus g h)=plus (comp f g) (comp f h)
  factor_right (f : Hom a b) (g : Hom c a) : comp f (twice g)=twice (comp f g)
  factor_left (f : Hom a b) (g : Hom c a) : comp (twice f) g=twice (comp f g)
  trace : Hom a a → Laurent
  trace_add (f g : Hom a a) : trace (plus f g)=add (trace f) (trace g)
  trace_two (f : Hom a a) : trace (twice f)=mul Prisms.two (trace f)
  r : Hom x y
  s : Hom y x
  cupX : Hom vacuum x
  cupY : Hom vacuum y
  capX : Hom x vacuum
  square : comp s r=plus (id x) (comp cupX capX)
  digonR : comp r cupX=twice cupY
  digonS : comp s cupY=twice cupX
  one_circle : trace (comp cupX capX)=Prisms.three
  two_circles : trace (id x)=mul Prisms.three Prisms.three

def stack (S : Spider) : Nat → S.Hom S.x S.x
  | 0 => S.id S.x
  | n+1 => S.comp (stack S n) (S.comp S.s S.r)

def mult {S : Spider} {a b : S.Obj} (f : S.Hom a b) : Nat → S.Hom a b
  | 0 => f
  | n+1 => S.twice (mult (S:=S) f n)

private theorem capped (S : Spider) (n : Nat) :
    S.comp (stack S n) S.cupX=mult (S:=S) S.cupX (2*n) := by
  induction n with
  | zero => exact S.id_comp _
  | succ n ih =>
    rw [stack,S.assoc,S.assoc,S.digonR,S.factor_right,S.digonS,
      S.factor_right,S.factor_right,ih]
    rw [Nat.mul_succ];rfl

private theorem scale_left (S : Spider) {a b c : S.Obj} (f : S.Hom b c) (g : S.Hom a b) (n : Nat) :
    S.comp (mult (S:=S) f n) g=mult (S:=S) (S.comp f g) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mult,S.factor_left,ih,mult]

def digons (p : Laurent) : Nat → Laurent
  | 0 => p
  | n+1 => mul Prisms.two (digons p n)

private theorem closed_digons (S : Spider) {a : S.Obj} (f : S.Hom a a) (n : Nat) :
    S.trace (mult (S:=S) f n)=digons (S.trace f) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mult,S.trace_two,ih,digons]

theorem rung_recurrence (S : Spider) (n : Nat) :
    S.trace (stack S (n+1))=add (S.trace (stack S n)) (digons Prisms.three (2*n)) := by
  rw [stack,S.square,S.add_right,S.comp_id,←S.assoc,capped,scale_left,
    S.trace_add,closed_digons,S.one_circle]

private theorem digon_monic (n : Nat) : Monic (digons Prisms.three n) (2+(n:Int)) := by
  induction n with
  | zero => exact three_top
  | succ n ih =>
    have h := monic_mul two_top ih
    simpa only [digons,Int.natCast_succ,show (1:Int)+(2+n)=2+(n+1) by omega] using h

theorem ring_monic (S : Spider) (k : Nat) : Monic (S.trace (stack S (3+k))) (6+2*(k:Int)) := by
  have base : Bounded (S.trace (stack S 0)) 4 := by
    rw [stack,S.two_circles]
    exact bounded_mul _ _ three_top.1 three_top.1
  have first : Bounded (S.trace (stack S 1)) 4 := by
    rw [rung_recurrence]
    apply bounded_add _ _ _ base
    intro t ht
    have := three_top.1 t ht
    omega
  have second : Bounded (S.trace (stack S 2)) 4 := by
    rw [rung_recurrence]
    exact bounded_add _ _ _ first (digon_monic 2).1
  induction k with
  | zero =>
    rw [Nat.add_zero, rung_recurrence]
    exact monic_add_lower second (digon_monic 4) (by decide)
  | succ k ih =>
    rw [show 3+(k+1)=(3+k)+1 by omega,rung_recurrence]
    have h := monic_add_lower ih.1 (digon_monic (2*(3+k))) (by
      simp only [Int.natCast_mul,Int.natCast_add,Int.cast_ofNat_Int];omega)
    simpa only [Int.natCast_mul,Int.natCast_add,Int.cast_ofNat_Int,Int.natCast_succ,
      show (2:Int)+2*(3+k)=6+2*(k+1) by omega] using h

end MuThree.PrismRungs
