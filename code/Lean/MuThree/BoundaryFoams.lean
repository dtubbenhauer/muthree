import MuThree.MixedHom

/-! A ring-independent formulation of the two pictures in MPT14, Lemma
3.7. A generator and a closing test are glued to a closed foam up to
isotopy. The pictures assert an equality of that capped foam before
any scalar evaluation. Khovanov 2004, Corollary 2 supplies the integral
basis only on closed webs. -/
namespace MuThree.BoundaryFoams
open MixedHom

structure Drawing (Closed : Type) where
  Gen : Type
  Test : Type
  cap : Gen → Test → Closed

def present {Closed : Type} (D : Drawing Closed) (eval : Closed → Int) : Presentation :=
  ⟨D.Gen,D.Test,fun g t => eval (D.cap g t)⟩

structure Turning {Closed : Type} (A B : Drawing Closed) where
  turn : A.Gen → B.Gen
  untilt : B.Gen → A.Gen
  turn_back (g : A.Gen) : untilt (turn g)=g
  turn_forward (g : B.Gen) : turn (untilt g)=g
  test : B.Test → A.Test
  back : A.Test → B.Test
  cap_back (t : A.Test) : test (back t)=t
  cap_equal (g : A.Gen) (t : B.Test) : B.cap (turn g) t=A.cap g (test t)

def bending {A B : Drawing C} (r : Turning A B) (eval : C → Int) :
    Bending (present A eval) (present B eval) where
  bend := r.turn
  unbend := r.untilt
  undo := r.turn_back
  redo := r.turn_forward
  moveTest := r.test
  backTest := r.back
  tests := r.cap_back
  value g t := congrArg eval (r.cap_equal g t)

structure FoamTheory where
  Boundary : Type
  legs : Boundary → Nat
  Web : Boundary → Type
  ClosedWeb : Type
  ClosedFoam : Type
  join : Web s → Web s → ClosedWeb
  openDrawing : Web s → Web s → Int → Drawing ClosedFoam
  closedDrawing : ClosedWeb → Int → Drawing ClosedFoam
  eval : ClosedFoam → Int
  coeff : ClosedWeb → Int → Nat
  /-- Straightening the b corners in the ball changes the boundary grading
  by b. Turning and unturning are inverse isotopies of the generators. -/
  turning {s} (W V : Web s) (k : Int) : Turning (openDrawing W V k)
    (closedDrawing (join W V) (k-legs s))
  /-- Graded integral freeness of a closed foam state space. -/
  khovanov (X : ClosedWeb) (d : Int) : Basis (present (closedDrawing X d) eval) (coeff X d)
  dual {s} (W V : Web s) (d : Int) : coeff (join V W) d=coeff (join W V) d
  balanced (X : ClosedWeb) (d : Int) : coeff X (-d)=coeff X d

theorem mixed_basis (T : FoamTheory) {s} (W V : T.Web s) (k : Int) :
    Nonempty (Basis (present (T.openDrawing W V k) T.eval)
      (T.coeff (T.join W V) (k-T.legs s))) :=
  ⟨pullBasis (bending (T.turning W V k) T.eval) (T.khovanov _ _)⟩

theorem degree_zero_and_below (T : FoamTheory) {s} (W V : T.Web s)
    (top : T.coeff (T.join W V) (T.legs s)=1)
    (above : ∀ d : Int, (T.legs s:Int)<d → T.coeff (T.join W V) d=0) :
    Nonempty (Basis (present (T.openDrawing W V 0) T.eval) 1) ∧
    Nonempty (Basis (present (T.openDrawing V W 0) T.eval) 1) ∧
    ∀ k : Int, k<0 → Nonempty (Basis (present (T.openDrawing W V k) T.eval) 0) ∧
      Nonempty (Basis (present (T.openDrawing V W k) T.eval) 0) := by
  obtain ⟨h,q,below⟩ := lowest_terms (T.legs s) _ _ (T.dual W V) (T.balanced _) top above
  refine ⟨h ▸ mixed_basis T W V 0,q ▸ mixed_basis T V W 0,?_⟩
  intro k hk
  exact ⟨(below k hk).1 ▸ mixed_basis T W V k,(below k hk).2 ▸ mixed_basis T V W k⟩

end MuThree.BoundaryFoams
