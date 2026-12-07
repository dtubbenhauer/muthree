import MuThree.BinaryGeometryLevels

/-! ## The ring and theta graphs (Sections 2C and 3A)

A direction bit is indexed by its actual edge. The theta shares a single
edge between the two rings. Its other two routes each run through four
bivalent vertices. All bits on a five-edge route must therefore agree.
-/

namespace MuThree.BinaryGeometry.Small
open BinaryRail.Orientations MuThree.BinaryGeometry

/-- Bivalent vertices on the route with consecutive directed edge bits. -/
def pathFits : List Bool → Prop
  | [] | [_] => True
  | a :: b :: rest => bivalent a b = true ∧ pathFits (b::rest)

theorem constant_path (a : Bool) (rest : List Bool) :
    pathFits (a::rest) ↔ ∀ b ∈ rest, b = a := by
  induction rest generalizing a with
  | nil => simp [pathFits]
  | cons b bs ih =>
    rw [pathFits, bivalent_iff, ih, List.forall_mem_cons]
    constructor
    · rintro ⟨rfl,h⟩
      exact ⟨rfl,h⟩
    · rintro ⟨rfl,h⟩
      exact ⟨rfl,h⟩

/-- Equality to a constant edge vector follows from the local incidence
condition. This also works for an arbitrary number of subdivisions. -/
theorem path_extends_uniquely (a : Bool) (bs : List Bool) :
    pathFits (a::bs) ↔ bs = List.replicate bs.length a := by
  rw [constant_path]
  induction bs with
  | nil => simp
  | cons b bs ih => simp only [List.forall_mem_cons, List.length_cons, List.replicate_succ, List.cons.injEq, ih]

abbrev Route := Bool × Bool × Bool × Bool × Bool

def routeEdges (p : Route) : List Bool :=
  [p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2]

def coherent (b : Bool) : Route := (b,b,b,b,b)

theorem route_fits (p : Route) :
    pathFits (routeEdges p) ↔ p = coherent p.1 := by
  obtain ⟨a,b,c,d,e⟩ := p
  simp [routeEdges, constant_path, coherent]

/-- Walk the six edges of the flower's hexagonal red cycle and then return
to the first edge to check the final bivalent vertex. -/
def ringFits (first : Bool) (rest : Route) :=
  pathFits ([first] ++ routeEdges rest ++ [first])

theorem ring_fits_iff (first : Bool) (rest : Route) :
    ringFits first rest ↔ rest = coherent first := by
  obtain ⟨a,b,c,d,e⟩ := rest
  simp [ringFits, routeEdges, constant_path, coherent]

theorem ring_census :
    let census := [(false, coherent false), (true, coherent true)]
    census.Nodup ∧ census.length = 2 ∧
    ∀ first rest, ringFits first rest ↔ (first,rest) ∈ census := by
  refine ⟨by decide,rfl,?_⟩
  intro b p
  cases b <;> simp [ring_fits_iff]

/-- All routes are indexed from the octagon A to the hexagon B. The first
and last bits determine the incidences at the two branching vertices. -/
def thetaFits (ab : Bool) (p q : Route) : Prop :=
  pathFits (routeEdges p) ∧ pathFits (routeEdges q) ∧
  ab.toNat + p.1.toNat + q.1.toNat = 2 ∧
  (!ab).toNat + (!p.2.2.2.2).toNat + (!q.2.2.2.2).toNat = 1

def thetaCensus : List (Bool × Route × Route) :=
  [(false,coherent true,coherent true), (true,coherent false,coherent true),
   (true,coherent true,coherent false)]

theorem theta_census :
    thetaCensus.Nodup ∧ thetaCensus.length = 3 ∧
    ∀ ab p q, thetaFits ab p q ↔ (ab,p,q) ∈ thetaCensus := by
  refine ⟨by simp [thetaCensus,coherent],rfl,?_⟩
  intro ab p q
  constructor
  · rintro ⟨hp,hq,ha,_⟩
    have hp' := (route_fits p).mp hp
    have hq' := (route_fits q).mp hq
    generalize hu : p.1 = u at *
    generalize hv : q.1 = v at *
    subst p q
    cases ab <;> cases u <;> cases v <;> simp_all [thetaCensus, coherent]
  · intro h
    simp only [thetaCensus,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> simp [thetaFits, route_fits, coherent]

end MuThree.BinaryGeometry.Small
