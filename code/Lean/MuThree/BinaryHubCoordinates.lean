import MuThree.BinaryGeometryDoubleLinks

/-! Coordinates of all physical double hubs, including their banks.
For a polygon edge on the boundary its other hub is on the rim.
For a chord the two hubs are in the two different polygon cells. -/
namespace MuThree.BinaryGeometry.HubCoordinates
open Cells Disk Web Numbering Incidence FoamSites MarkedCensus PhysicalMinimal Sectors

def decode (p : Layout) : Edge p → Bool → Hub p
  | .inl k,b => if b=reversedFree k.val then .inside (freeSide p k) else .rim (exposedKey p k)
  | .inr j,b => .inside (joinSide p j b)

def code (p : Layout) : Hub p → Edge p × Bool
  | .inside s => address p s
  | .rim x => let a := address p x.val; (a.1,!a.2)

theorem code_decode (p : Layout) (e : Edge p) (b : Bool) : code p (decode p e b)=(e,b) := by
  cases e with
  | inr j => exact address_join p j b
  | inl k =>
    by_cases h : b=reversedFree k.val
    · simp [decode,code,h,address_free]
    · simp [decode,code,h,exposedKey,address_free];cases b <;> cases h' : reversedFree k.val <;> simp_all

theorem decode_code (p : Layout) (d : Hub p) : decode p (code p d).1 (code p d).2=d := by
  cases d with
  | inside s =>
    cases h : owner p s.val.1 s.val.2 with
    | none =>
      have unglued : (binary p).glued s=false := by change (owner p _ _).isSome=false;rw [h];rfl
      let x : Exposed (binary p) := ⟨s,unglued⟩
      let k := nameOf p x
      have eq : freeSide p k=s := congrArg Subtype.val (named_inverse p x)
      rw [←eq]
      simp [code,decode,address_free]
    | some jb =>
      obtain ⟨j,b⟩ := jb
      let u : NamedJoin p := ⟨j,(owner_spec p s j b h).1⟩
      have eq : joinSide p u b=s := Subtype.ext (owner_spec p s j b h).2
      rw [←eq]
      simp [code,decode,address_join]
  | rim x =>
    let k := nameOf p x
    have eq : exposedKey p k=x := named_inverse _ _
    rw [←eq]
    simp [code,decode,exposedKey,address_free]

theorem stored_code (p : Layout) (d : Hub p) :
    stored p d=(forget (code p d).1,(code p d).2) := by
  cases d with
  | inside s => exact numbered_address p s
  | rim x => simp [stored,code,numbered_address,invert]

private theorem forget_inj {p : Layout} : ∀ {x y : Edge p}, forget x=forget y → x=y := by
  rintro (x|x) (y|y) eq <;> simp [forget] at eq <;> congr 1 <;> exact Subtype.ext eq

theorem stored_inj (p : Layout) {d e : Hub p} (eq : stored p d=stored p e) : d=e := by
  rw [stored_code,stored_code] at eq
  have n := forget_inj (congrArg Prod.fst eq)
  have b := congrArg Prod.snd eq
  calc d = decode p (code p d).1 (code p d).2 := (decode_code p d).symm
       _ = decode p (code p e).1 (code p e).2 := by rw [n];exact congrArg _ b
       _ = e := decode_code p e

theorem reverse_code (p : Layout) (d : Hub p) :
    code p ((sewn _).reverse d)=((code p d).1,!(code p d).2) := by
  have h := reversed p d
  rw [stored_code,stored_code] at h
  have b := congrArg Prod.snd h
  exact Prod.ext (forget_inj (congrArg Prod.fst h)) b

def contactEdge (p : Layout) : Contact p → Edge p :=
  Quotient.lift (fun d => (code p d).1) (by
    intro d e h
    rcases h with rfl|rfl
    · rfl
    · exact (congrArg Prod.fst (reverse_code p d)).symm)

def edgeContact (p : Layout) (e : Edge p) : Contact p := contact p (decode p e false)

theorem edge_contact (p : Layout) (e : Edge p) : contactEdge p (edgeContact p e)=e :=
  congrArg Prod.fst (code_decode p e false)

theorem contact_edge (p : Layout) (c : Contact p) : edgeContact p (contactEdge p c)=c := by
  induction c using Quotient.inductionOn with
  | _ d =>
    apply (same_contact p _ d).2
    change decode p (code p d).1 false=d ∨ d=(sewn _).reverse (decode p (code p d).1 false)
    cases h : (code p d).2 with
    | false => exact Or.inl (h ▸ decode_code p d)
    | true =>
      right
      apply stored_inj p
      rw [reversed,stored_code,stored_code,code_decode,h]
      rfl

end MuThree.BinaryGeometry.HubCoordinates
