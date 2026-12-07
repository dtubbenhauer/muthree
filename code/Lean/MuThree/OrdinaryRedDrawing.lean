import MuThree.OrdinaryPigmentSites
import MuThree.OrdinaryRedValence
import MuThree.BinaryGeometryRobert

/-! Every actual selected face of every ordinary flower chain, including
the two cap configurations. The finite charts read its marked perimeter,
red contacts, gray pairs and short branch from the literal honeycomb sides.
The two circulations below are honest distinct fitting orientations. -/
namespace MuThree.Ladder.Axial.Indexed
open MuThree.OrdinaryPigmentSites
open StripAxial (Chart chartAt)
open MuThree.RedGrading RedPigmentMovie

def anchor (ms:List Bool) : Place→Nat
  | .top c | .bottom c => min c.toNat ms.length
  | .upper i | .lower i=>i.toNat
def position (ms:List Bool) : Place→Position
  | .top c=>if c≤ms.length then .topWest else .topEast
  | .bottom c=>if c≤ms.length then .bottomWest else .bottomEast
  | .upper _=>.upper | .lower _=>.lower
def surrounding (ms:List Bool) (p:Place) := chartAt ms (anchor ms p)

theorem located (ms:List Bool) (p:Place) (h:Valid (ms.length+1) p) :
    anchor ms p≤ms.length ∧ StripChainGeometry.translate (anchor ms p) (relative (position ms p))=coords p := by
  cases p with
  | upper i | lower i=>
    have lo:0≤i:=h.1
    have hi:i<(ms.length:Int)+1:=by simpa using h.2
    simp only [anchor,position,relative,StripChainGeometry.translate,coords,Prod.mk.injEq,Int.toNat_of_nonneg lo]
    omega
  | top c | bottom c=>
    have lo:0≤c:=h.1
    have hi:c≤(ms.length:Int)+1:=by simpa using h.2
    by_cases nearby:c≤(ms.length:Int)
    · have small:min c.toNat ms.length=c.toNat:=Nat.min_eq_left (by omega)
      simp only [anchor,position,if_pos nearby,small,relative,StripChainGeometry.translate,coords,Prod.mk.injEq,Int.toNat_of_nonneg lo]
      omega
    · have last:c=(ms.length:Int)+1:=by omega
      have small:min c.toNat ms.length=ms.length:=Nat.min_eq_right (by omega)
      simp only [anchor,position,if_neg nearby,small,relative,StripChainGeometry.translate,coords,Prod.mk.injEq]
      omega

theorem marked_from_tile (ms:List Bool) (p:Place) (h:Valid (ms.length+1) p) :
    markedAt (surrounding ms p) (position ms p)=marked ms p := by
  cases p with
  | upper i | lower i=>rfl
  | top c | bottom c=>
    have limits:0≤c ∧ c≤(ms.length:Int)+1:=by simpa [Valid] using h
    by_cases inside:c≤(ms.length:Int)
    · have anchorEq:min c.toNat ms.length=c.toNat:=Nat.min_eq_left (by omega)
      by_cases z:c=0
      · subst c;simp [surrounding,anchor,position,markedAt,marked,chartAt]
      · have nz:c.toNat≠0:=by omega
        have pos:0<c:=by omega
        simp [surrounding,anchor,position,inside,anchorEq,markedAt,marked,chartAt,nz,pos]
    · have last:c=(ms.length:Int)+1:=by omega
      have anchorEq:min c.toNat ms.length=ms.length:=Nat.min_eq_right (by omega)
      simp [surrounding,anchor,position,inside,anchorEq,markedAt,marked,chartAt,last,show ¬(ms.length:Int)+1≤ms.length by omega,show 0<(ms.length:Int)+1 by omega]

theorem degree_from_tile (ms:List Bool) (p:Place) (h:Valid (ms.length+1) p) :
    redDegree (surrounding ms p) (position ms p)=(incident (ms.length+1:Nat) p).length := by
  cases p with
  | upper i | lower i=>rfl
  | top c | bottom c=>
    have limits:0≤c ∧ c≤(ms.length:Int)+1:=by simpa [Valid] using h
    by_cases inside:c≤(ms.length:Int)
    · have anchorEq:min c.toNat ms.length=c.toNat:=Nat.min_eq_left (by omega)
      have stat:=(StripAxial.slot_status ms c.toNat (by omega)).1
      have a:0<c.toNat ↔ 0<c:=by omega
      have lt:c<(ms.length:Int)+1:=by omega
      simp [surrounding,anchor,position,inside,anchorEq,redDegree,stat,a,incident,lt]
      split <;> simp_all
    · have last:c=(ms.length:Int)+1:=by omega
      have anchorEq:min c.toNat ms.length=ms.length:=Nat.min_eq_right (by omega)
      simp [surrounding,anchor,position,inside,anchorEq,redDegree,chartAt,incident,last,show ¬(ms.length:Int)+1≤ms.length by omega,show 0<(ms.length:Int)+1 by omega]

theorem local_paint (ms:List Bool) (p:Place) (h:Valid (ms.length+1) p) :
    inspect (surrounding ms p) (position ms p)=some true ∧
    proper (surrounding ms p)=some true ∧ tint (coords p)=color p := by
  refine ⟨physical_faces _ _,proper_paint _,?_⟩
  cases p <;> simp [tint,color,coords] <;> omega

private theorem bounds (ms:List Bool) (p:Place) (h:Valid (ms.length+1) p) :
    (incident (ms.length+1:Nat) p).length≤perimeter ms p ∧
      perimeter ms p-(incident (ms.length+1:Nat) p).length≤1 := by
  rw [←degree_from_tile ms p h];simp only [perimeter,←marked_from_tile ms p h]
  generalize surrounding ms p=c
  generalize position ms p=v
  obtain ⟨w,e⟩:=c
  cases v <;> cases w <;> cases e <;> simp [redDegree,markedAt] <;> (repeat' split) <;> decide

def actualLanding (ms:List Bool) (e:E (ms.length+1)) (d:Bool) :=
  let sides:=ends (bond _ e)
  let p:=if d then sides.2 else sides.1
  let q:=if d then sides.1 else sides.2
  landing (surrounding ms p) (position ms p) (StripChainGeometry.translate (-(anchor ms p:Int)) (coords q))

def drawing (ms:List Bool) : Drawing (graph ms) where
  paired i:=by rw [degree_count];exact (bounds ms (vertex _ i) (vvalid _ i)).1
  circleOrDigon i:=by unfold grayPairs;rw [degree_count];exact (bounds ms (vertex _ i) (vvalid _ i)).2
  exact:=⟨arrow (circulating ms false),fits ms false⟩
  bipart i:=color (vertex _ i)
  opposite:=opposite ms
  shortLanding:=actualLanding ms
  noContact _ _:=contact_free _ _ _
  arcs:=3*(ms.length+1)+3

/-- Count every actual matching arc from the gray-pair census. -/
theorem gray_pairs (ms:List Bool) : ((List.finRange (graph ms).v).map (grayPairs (graph ms))).sum=(drawing ms).arcs := by
  have h:=degree_adjustment (graph ms) (drawing ms).paired (drawing ms).exact
  change -2*((4*(ms.length+1)+2:Nat):Int)+(5*(ms.length+1)+1:Nat)+_=0 at h
  change _=3*(ms.length+1)+3;omega

def lambda (ms:List Bool) := ((Affine.bitWords (graph ms).e).filter (fitting (graph ms))).length

theorem two_fits (ms:List Bool) : 2≤lambda ms := by
  classical
  let n:=ms.length+1
  let a:E n→Bool:=arrow (circulating ms false)
  let b:E n→Bool:=arrow (circulating ms true)
  have ab:a≠b:=by
    let e:=eind n (.topIn 0) (by simp [edgeValid,n])
    intro eq;have bad:=congrFun eq e
    simp [a,b,arrow,e,e_inv,circulating] at bad
  have mem (r:Bool) : arrow (circulating ms r)∈(Affine.bitWords (graph ms).e).filter (fitting (graph ms)) :=
    List.mem_filter.mpr ⟨OrdinaryPlanar.words_complete _,(fits ms r).1⟩
  exact BinaryGeometry.Robert.length_subset [a,b] _ (by simp [ab]) (fun t ht=>by
    rcases List.mem_cons.mp ht with rfl|last
    · exact mem false
    · rw [List.mem_singleton.mp last];exact mem true)

end MuThree.Ladder.Axial.Indexed
