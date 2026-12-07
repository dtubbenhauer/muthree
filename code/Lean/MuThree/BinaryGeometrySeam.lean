import MuThree.BinaryGeometryDouble

/-! At a cut inside base cell j after t ears, determine which polygon
corners have been read. A cycle vertex above an edge belongs to the later
endpoint, and each marked subdivision stays with its own corner. Reading
the complete signed stars shows precisely where those times disagree. -/
namespace MuThree.BinaryGeometry.Seam
open BinaryRail MuThree.BinaryGeometry.Cells MuThree.BinaryGeometry.Numbering MuThree.BinaryGeometry.Incidence
open MuThree.BinaryGeometry.PhysicalMinimal MuThree.BinaryGeometry.MarkedCensus

def Past (j t : Nat) : FreeKey→Prop
  | .cap r _ => r=false
  | .ear g a _ => g<j ∨ g=j ∧ a<t
  | .top g a => g<j ∨ g=j ∧ a≤t
  | .topEnd g | .bottom g _ => g<j

def Finished (j t : Nat) : Name→Prop
  | .free (.cap r _) => r=false
  | .chord (.ear g a) | .free (.ear g a _) | .free (.top g a) => g<j ∨ g=j ∧ a<t
  | .free (.topEnd g) | .free (.bottom g _) => g<j
  | .chord (.rung g) => g≤j

def lower : Nat→FreeKey | 0 => .cap false 4 | j+1 => .bottom j true

def Gate (j t : Nat) (v : FreeKey) (e : Name) : Prop :=
  (v=.top j t ∧ e=.free (.top j t)) ∨ (v=lower j ∧ e=.free (.bottom j false))

/-- For an incident red edge, disagreement between its cycle-hub ownership
and its corner occurs exactly at the two named rail contacts. This statement
is on the complete signed star of every actual polygon corner. -/
theorem ownership (p : Layout) (j t : Nat) (hj : j<p.gaps) (ht : t≤p.height j)
    (v : NamedFree p) (ed : Signed) (incident : ed∈railStar p v.val) :
    (Finished j t ed.1 ↔ Past j t v.val ∧ ¬Gate j t v.val ed.1) := by
  obtain ⟨v,hv⟩ := v
  have side (g : Nat) (eq : g=j) : p.height g=p.height j := congrArg p.height eq
  cases v with
  | cap r k =>
    cases r <;> cases k with
    | zero =>
      simp only [railStar] at incident
      simp_all [Finished,Past,Gate,lower]
      all_goals grind [lower]
    | succ k =>
      simp only [railStar] at incident
      all_goals try split at incident
      all_goals simp_all [Finished,Past,Gate,lower] <;> grind [lower]
  | ear g a k =>
    cases k <;> simp [railStar] at incident <;> rcases incident with h|h <;> first | subst ed | skip
    all_goals simp_all [Finished,Past,Gate,lower] <;> grind [lower]
  | top g a =>
    cases a <;> simp [railStar] at incident
    all_goals grind [Finished,Past,Gate,lower]
  | topEnd g =>
    simp [railStar] at incident
    grind [Finished,Past,Gate,lower]
  | bottom g r =>
    cases r <;> simp [railStar] at incident
    all_goals grind [Finished,Past,Gate,lower]

end MuThree.BinaryGeometry.Seam
