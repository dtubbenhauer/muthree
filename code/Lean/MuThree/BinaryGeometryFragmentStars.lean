import MuThree.BinaryGeometrySectors

/-! The four finite corner rosters of Appendix CD. Slots 0,1 are the
incoming top/bottom rails and slots 2,3 the outgoing rails. Slots from 4
onwards are internal polygon edges. Each row records the actual mark and
the signed clockwise incidences at that corner. -/
namespace MuThree.BinaryGeometry.FragmentStars
open BinaryRail MuThree.BinaryGeometry.Cells MuThree.BinaryGeometry.Numbering MuThree.BinaryGeometry.Incidence
open MuThree.BinaryGeometry.Pieces MuThree.BinaryGeometry.Schedule MuThree.BinaryGeometry.MarkedCensus
open MuThree.BinaryGeometry.PhysicalMinimal MuThree.BinaryGeometry.Sectors MuThree.BinaryGeometry.Marked

inductive Kind where | left | A | D | right deriving DecidableEq,Repr
inductive Piece where | left | move (step : Tag) | right deriving DecidableEq,Repr

def kind : Piece→Kind
  | .left => .left | .move (.A ..) => .A | .move (.D _) => .D | .right => .right

abbrev Row (E : Type) := Bool × List (E×Bool)

def rows : Kind→List (Row Nat)
  | .left => [(false,[(2,false),(4,false),(5,false)]),(true,[(9,true),(4,true),(3,false)]),
              (true,[(5,true),(6,false)]),(true,[(6,true),(7,false)]),
              (true,[(7,true),(8,false)]),(true,[(8,true),(9,false)])]
  | .A => [(true,[(5,false),(4,false),(0,true)]),(false,[(2,false),(4,true),(9,true)]),
           (true,[(6,false),(5,true)]),(true,[(7,false),(6,true)]),
           (true,[(8,false),(7,true)]),(true,[(9,false),(8,true)])]
  | .D => [(true,[(4,false),(0,true)]),(true,[(1,true),(5,false)]),
           (false,[(2,false),(6,false),(4,true)]),(true,[(5,true),(6,true),(3,false)])]
  | .right => [(true,[(4,false),(0,true)]),(true,[(1,true),(5,false)]),
               (false,[(7,false),(6,false),(4,true)]),(true,[(5,true),(6,true),(11,true)]),
               (true,[(8,false),(7,true)]),(true,[(9,false),(8,true)]),
               (true,[(10,false),(9,true)]),(true,[(11,false),(10,true)])]

def vertices (p : Layout) : Piece→List FreeKey
  | .left => leftKeys | .move a => innerKeys a | .right => lastKeys p ++ rightKeys p

def rename (p : Layout) : Piece→Nat→Name
  | .left,2 => .free (.top 0 0)
  | .left,3 => .free (.bottom 0 false)
  | .left,4 => .chord (.rung 0)
  | .left,k => .free (.cap false (k-5))
  | .move (.A j t),0 => .free (.top j t)
  | .move (.A j _),1 | .move (.A j _),3 => .free (.bottom j false)
  | .move (.A j t),2 => .free (.top j (t+1))
  | .move (.A j t),4 => .chord (.ear j t)
  | .move (.A j t),k => .free (.ear j t (k-5))
  | .move (.D j),0 => .free (.top j (p.height j))
  | .move (.D j),1 => .free (.bottom j false)
  | .move (.D j),2 => .free (.top (j+1) 0)
  | .move (.D j),3 => .free (.bottom (j+1) false)
  | .move (.D j),4 => .free (.topEnd j)
  | .move (.D j),5 => .free (.bottom j true)
  | .move (.D j),_ => .chord (.rung (j+1))
  | .right,0 => .free (.top (p.gaps-1) (p.height (p.gaps-1)))
  | .right,1 => .free (.bottom (p.gaps-1) false)
  | .right,4 => .free (.topEnd (p.gaps-1))
  | .right,5 => .free (.bottom (p.gaps-1) true)
  | .right,6 => .chord (.rung p.gaps)
  | .right,k => .free (.cap true (k-7))

def admissible (p : Layout) : Piece→Prop
  | .move s => validTag p s | _ => True

def mapRow (f : A→B) (r : Row A) : Row B := (r.1,r.2.map (fun e=>(f e.1,e.2)))

theorem same_stars (p : Layout) (q : Piece) (h : admissible p q) :
    (vertices p q).map (fun k=>(keyMark k,railStar p k))=(rows (kind q)).map (mapRow (rename p q)) := by
  have hp := p.nonempty
  cases q with
  | left => rfl
  | right =>
    have ar : p.gaps-1+1=p.gaps := by omega
    simp [vertices,lastKeys,rightKeys,keyMark,railStar,ar,rows,kind,mapRow,rename]
  | move s =>
    cases s with
    | A j t => rfl
    | D j =>
      change j+1<p.gaps at h
      simp [vertices,innerKeys,keyMark,railStar,show j+1≠p.gaps by omega,rows,kind,mapRow,rename]

/-- The above tables are literally the marked and signed material cycles
of the chosen piece for every word, independent of the adjacent letters. -/
theorem local_diagrams (p : Layout) (q : Piece) (h : admissible p q)
    (k : NamedFree p) (hk : k.val∈vertices p q) :
    (marks p (exposedKey p k),(around p (exposedKey p k)).map (stored p)) ∈ (rows (kind q)).map (mapRow (rename p q)) := by
  rw [←same_stars p q h,marks_key,physical_star,name_exposed]
  exact List.mem_map.mpr ⟨k.val,hk,rfl⟩

end MuThree.BinaryGeometry.FragmentStars
