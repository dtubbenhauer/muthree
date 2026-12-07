import Applications.IntegralFork
import MuThree.OrdinaryNegativeLegs

/-! A partial set of grafted physical negative legs, its doubled fork
ribbon and its positive tripod boundary. An old matching edge acquires two
new trivalent hubs on its web and matching banks. The two fork branches
form an internal digon; the retained old endpoints are fixed by their
coordinate rays, including parallel material and matching edges. -/
noncomputable section
namespace MuThree.Application.OrdinaryForkRibbon
open OrdinaryMixed OrdinaryNegativeLegs

variable {ms:List Bool} {rev:Bool}
abbrev Name (ms:List Bool) (rev:Bool) := {q:ℕ×ℕ // q∈inventory ms rev}
def key (a:Site ms rev) : Name ms rev :=
  ⟨(a.val.place,a.val.index),(exactly ms rev _ _).mpr ⟨a,rfl,rfl⟩⟩

private theorem key_inj {a b:Site ms rev} (eq:key a=key b) : a=b := by
  apply Subtype.ext;apply Dart.ext
  · exact congrArg (fun y:Name ms rev=>y.val.1) eq
  · exact congrArg (fun y:Name ms rev=>y.val.2) eq

private def material (q:Name ms rev) := ((exactly ms rev q.val.1 q.val.2).mp q.property).choose

private theorem name_material (q:Name ms rev) : key (material q)=q := by
  apply Subtype.ext;apply Prod.ext
  · exact ((exactly ms rev q.val.1 q.val.2).mp q.property).choose_spec.1
  · exact ((exactly ms rev q.val.1 q.val.2).mp q.property).choose_spec.2

def roster (ms:List Bool) (rev:Bool) := (inventory ms rev).attach.map material

theorem roster_nodup (ms:List Bool) (rev:Bool) : (roster ms rev).Nodup :=
  List.pairwise_map.mpr ((List.nodup_attach.mpr (inventory_unique ms rev)).imp
    (fun ne eq=>ne (by simpa [name_material] using congrArg key eq)))

theorem roster_full (a:Site ms rev) : a∈roster ms rev :=
  List.mem_map.mpr ⟨key a,List.mem_attach _ _,key_inj (name_material _)⟩

instance site_finite (ms:List Bool) (rev:Bool) : Fintype (Site ms rev) := by
  classical
  exact Fintype.ofList (roster _ _) roster_full

instance site_eq (ms:List Bool) (rev:Bool) : DecidableEq (Site ms rev) := Classical.decEq _

theorem cardinal (ms:List Bool) (rev:Bool) : Fintype.card (Site ms rev)=3*(ms.length+1)+3 := by
  classical
  have iso:(roster ms rev).toFinset=Finset.univ:=Finset.eq_univ_of_forall (fun a=>List.mem_toFinset.mpr (roster_full a))
  rw [Fintype.card,←iso,List.toFinset_card_of_nodup (roster_nodup _ _)]
  simpa [roster] using site_count ms rev

def endpoint {s:Finset (Site ms rev)} (q:↥s×Bool) : Dart ms :=
  if q.2 then partner q.1.val.val else q.1.val.val

private theorem far_sign (a:Site ms rev) : negative rev (partner a.val)=false := by
  have gray:=((selected_iff ms rev a.val).mp a.property).1
  rw [(one_end _ gray).2 rev,a.property];rfl

theorem endpoint_injective {s:Finset (Site ms rev)} : Function.Injective (@endpoint ms rev s) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ eq
  cases b <;> cases d
  · simp only [endpoint,Bool.false_eq_true,↓reduceIte] at eq;exact Prod.ext (Subtype.ext (Subtype.ext eq)) rfl
  · have n:=congrArg (negative rev) eq
    simp only [endpoint,Bool.false_eq_true,↓reduceIte,far_sign,a.val.property] at n <;> contradiction
  · have n:=congrArg (negative rev) eq
    simp only [endpoint,Bool.false_eq_true,↓reduceIte,far_sign,c.val.property] at n <;> contradiction
  · have k:=congrArg (@partner ms) eq
    simp only [endpoint,↓reduceIte,partner_involution] at k;exact Prod.ext (Subtype.ext (Subtype.ext k)) rfl

def on {s:Finset (Site ms rev)} (d:Dart ms) : Option (↥s×Bool) := by
  classical
  exact if h:∃q,endpoint q=d then some h.choose else none

theorem on_end (s:Finset (Site ms rev)) (q:↥s×Bool) : on (endpoint q)=some q := by
  have h:∃w,endpoint w=endpoint q:=⟨q,rfl⟩
  simp only [on,dif_pos h,Option.some.injEq];exact endpoint_injective h.choose_spec

private theorem end_of_found {s:Finset (Site ms rev)} {d} {e:↥s×Bool} (hit:on d=some e) : endpoint e=d := by
  classical
  unfold on at hit;split at hit
  next h=>exact (Option.some.inj hit) ▸ h.choose_spec
  next=>contradiction

private theorem flip_end {s:Finset (Site ms rev)} (q:↥s) (b:Bool) : endpoint (q,!b)=partner (endpoint (q,b)) := by
  cases b <;> simp [endpoint,partner_involution]

inductive Flag (s:Finset (Site ms rev)) where
  | original (ray:Dart ms)
  | hub (site:↥s) (matching:Bool) (port:Fin 3)

def reversePort (j:Fin 3) : Fin 3 := if j=1 then 2 else 1

def edge (s:Finset (Site ms rev)) : Flag s→Flag s
  | .original d=> match on (s:=s) d with | none=>.original (partner d) | some q=>.hub q.1 q.2 0
  | .hub a b j=>if j=0 then .original (endpoint (a,b)) else .hub a (!b) (reversePort j)

def cycle (s:Finset (Site ms rev)) : Flag s→Flag s
  | .original d=>.original (turn d)
  | .hub a b j=>.hub a b (j+1)

theorem edge_invol (s:Finset (Site ms rev)) (f:Flag s) : edge s (edge s f)=f := by
  cases f with
  | original d=>
    cases h:on (s:=s) d with
    | none=>
      have no:on (s:=s) (partner d)=none := by
        cases n:on (s:=s) (partner d) with
        | none=>rfl
        | some q=>
          have eq:=end_of_found n
          obtain ⟨a,b⟩:=q
          have other:endpoint (a,!b)=d:=by rw [flip_end,eq,partner_involution]
          have both:=on_end s (a,!b);rw [other,h] at both;contradiction
      simp [edge,h,no,partner_involution]
    | some q=>simp [edge,h,end_of_found h]
  | hub a b j=>
    fin_cases j <;> simp [edge,reversePort,on_end]

/-- The two internal darts in the two-sided face of every attached
fork. Iterating around this face returns after precisely two steps. -/
theorem actual_digon (s:Finset (Site ms rev)) (a:↥s) :
    cycle s (edge s (.hub a false 2))=.hub a true 2 ∧
    cycle s (edge s (.hub a true 2))=.hub a false 2 := ⟨rfl,rfl⟩

theorem tripod_boundary (ms:List Bool) (rev:Bool) (firstPositive:Site ms rev→Bool) :
    (OrdinaryForkSites.boundary (roster ms rev) firstPositive).length=9*(ms.length+1)+9 := by
  rw [OrdinaryForkSites.tripods];simp only [roster,List.length_map,List.length_attach,site_count];omega

end MuThree.Application.OrdinaryForkRibbon
