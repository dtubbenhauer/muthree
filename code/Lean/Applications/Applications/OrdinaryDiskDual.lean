import Applications.OrdinaryThirdRow
import Applications.OrdinaryBoundaryCycle

/-! The physical domain for the depth rule of Russell: dual vertices are
occupied axial cells and outer sectors separated by the true univalent
legs. An outer sector borders every cell incident with an expanded
material edge traced before the next free ray, including subdivided
sides. Distances in this graph are mathlib shortest path distances. -/
noncomputable section
namespace MuThree.Application.OrdinaryDiskDual
open OrdinaryMixed OrdinaryConsecutive OrdinaryBoundary OrdinaryDualRoutes
open OrdinaryCutWindow OrdinaryCutDepth
open StripAxial (P Chart chartAt tiles splits marks edge shift)
open StripChainGeometry (translate)
open Double.Diagram (rot)

variable {ms:List Bool}

inductive Segment (s:Sector ms) : Dart ms→Prop where
 | start : Segment s s.val
 | next {a} : Segment s a → Free (turn a)=false → Segment s (partner (turn a))

def owners (c:Chart) (i:ℕ) : List P :=
  let f:=frame c;let a:=f.name (rot f.bound i);let ss:=(splits (tiles c) (marks c)).getD []
  (tiles c).filter (fun t=>(OrdinaryPigmentSites.rim ss t).contains (edge a.origin a.target))

def touches (s:Sector ms) (p:P) := ∃a:Dart ms,Segment s a ∧ Free (turn a)=false ∧
  ∃t∈owners (chartAt ms a.place) a.index,p=translate a.place t

def audited (c:Chart) (j:ℕ) := let f:=frame c
  match faceOf c j with
  | some (p,_)=> (owners c j).contains p && !((f.name (rot f.bound j)).free)
  | none=>false

def firstCheck (c:Chart) := let f:=frame c
  ∀j:Fin f.graph.size,f.bound≤j.val → (f.name j).free=true → audited c j=true
instance (c:Chart) : Decidable (firstCheck c) := by unfold firstCheck;infer_instance

set_option maxRecDepth 100000 in
private theorem checked : StripSix.options.all (fun w=>StripSix.options.all (fun e=>decide (firstCheck ⟨w,e⟩)))=true := by native_decide

private theorem first_rod (s:Sector ms) (p:P) (hp:peripheral s p) : touches s p := by
  obtain ⟨t,k,eq,rfl⟩:=hp
  let c:=chartAt ms s.val.place
  have pr:firstCheck c:=of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked c.west (StripSix.all_options c.west)) c.east (StripSix.all_options c.east))
  have h:=pr ⟨s.val.index,s.val.valid⟩ s.val.body s.property
  change faceOf c s.val.index=some (t,k) at eq
  change audited c s.val.index=true at h
  simp only [audited,eq,Bool.and_eq_true,List.contains_iff_mem,Bool.not_eq_true'] at h
  exact ⟨s.val,.start,h.2,t,h.1,rfl⟩

private theorem separate (p:P) : ¬shared p p := by
  have plain : ¬shared (0,0) (0,0) := by native_decide
  rintro ⟨i,j,a,b⟩
  apply plain
  have cancel (h l:Fin 6) (eq:corner p h=corner p l):corner (0,0) h=corner (0,0) l := by
    unfold corner StripAxial.plus at eq ⊢
    have x:=congrArg Prod.fst eq;have y:=congrArg Prod.snd eq
    apply Prod.ext <;> dsimp [StripAxial.xy,StripChainGeometry.center] at * <;> omega
  exact ⟨i,j,cancel _ _ a,cancel _ _ b⟩

inductive Edges (ms:List Bool) : Region ms→Region ms→Prop where
 | inside {p q} : occupied ms p → occupied ms q → shared p q → Edges ms (.tile p) (.tile q)
 | outer {s p} : touches s p → Edges ms (.sector s) (.tile p)
 | leg {s t} : Read s.val t.val → Edges ms (.sector s) (.sector t)

/-- All sector-to-cell incidences come from the material rays of that
exterior sector. Unoccupied coordinate labels are isolated. -/
def graph (ms:List Bool) : SimpleGraph (Region ms) where
  Adj a b:=a≠b ∧ (Edges ms a b ∨ Edges ms b a)
  symm _ _ h:=⟨Ne.symm h.1,h.2.symm⟩
  loopless _ h:=h.1 rfl

theorem crossing {x y:Region ms} (h:Cross ms x y) : (graph ms).Adj x y := by
  induction h with
  | tile a b shared=>
    refine ⟨?_,Or.inl (.inside a b shared)⟩
    intro eq;cases Region.tile.inj eq;exact separate _ shared
  | exposed p=>
    refine ⟨?_,Or.inl (.outer (first_rod _ _ p))⟩
    intro z;cases z
  | back h ih=>exact ih.symm

private theorem index_step (ms:List Bool) (j:ℕ) : atIndex ms (j+1)=advance (atIndex ms j) := by
  have pos:1<legs ms:=by unfold legs;have:=positive (ms:=ms);omega
  let N:=legs ms
  have limit:j%N<N:=Nat.mod_lt _ (by omega)
  have eq:(j+1)%N=(j%N+1)%N:=by simp
  apply Fin.ext
  change (j+1)%N=_
  rw [eq]
  by_cases h:j%N+1<N
  · exact (Nat.mod_eq_of_lt h).trans (by simp [advance,atIndex,N] at *;simp [h])
  · have same:j%N+1=N:=by omega
    rw [same,Nat.mod_self]
    simp [advance,atIndex,show ¬(j%legs ms+1<legs ms) from h]

private theorem before_step (B:Cut ms) (j:ℕ) :
    B.order (advance (atIndex ms (legs ms+j-1)))=sectorBefore B (j+1) := by
  unfold sectorBefore
  rw [←index_step]
  congr 2
  have pos:=positive (ms:=ms);unfold legs;omega

theorem across_leg (B:Cut ms) (j:ℕ) :
    (graph ms).Adj (.sector (sectorBefore B j)) (.sector (sectorBefore B (j+1))) := by
  let k:=atIndex ms (legs ms+j-1)
  have neq:k≠advance k := by
    by_cases h:k.val+1<legs ms
    · intro eq;have v:=congrArg Fin.val eq;simp [advance,h] at v
    · intro eq
      have v:=congrArg Fin.val eq
      simp only [advance,dif_neg h] at v
      change k.val=0 at v
      have sz:1<legs ms:=by unfold legs;have:=positive (ms:=ms);omega
      omega
  have next:=before_step B j
  change B.order (advance k)=sectorBefore B (j+1) at next
  rw [←next];change (graph ms).Adj (.sector (B.order k)) (.sector (B.order (advance k)))
  exact ⟨fun eq=>neq (B.order.injective (Region.sector.inj eq)),Or.inl (.leg (B.clockwise k))⟩

def geometry (B:Cut ms) : Dual B where
  Face:=Region ms
  G:=graph ms
  face:=id
  cross:=crossing
  across:=across_leg B

/-- Actual graph distance on the physical sector/cell dual. -/
theorem opposite_distance (B:Cut ms) :
    (graph ms).dist (.sector (sectorBefore B 0)) (.sector (sectorBefore B (arcs ms)))≤2*(ms.length+2) :=
  bounded (geometry B) _

/-- Every choice of first physical leg admits its honest cut, and the
associated upper permutation satisfies the source third-row bound. -/
theorem from_leg (s:Sector ms) (rev:Bool) (hn:1≤ms.length)
    (T:FlagKwon.Rectangle (arcs ms) 3) (R:OrdinaryThirdRow.Russell (geometry (starting s)) rev T)
    {D:ℕ} (G:FlagKwon.Orbit T D) (S:FlagKwon.Schensted) :
    (ms.length+5)/6≤OrdinaryThirdRow.third (WebMu.Revised.RSKBumping.computation (FlagLongest.word G.w)).p :=
  OrdinaryThirdRow.every_cut hn T R G S

end MuThree.Application.OrdinaryDiskDual
