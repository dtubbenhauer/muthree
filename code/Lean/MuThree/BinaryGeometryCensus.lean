import MuThree.BinaryGeometryCoordinates

/-! Global bijection for the binary construction. The objects counted here
are red edge directions of the actual side-paired web. The inverse uses the
raw geometric incidences, bounded edge fields, and the unbroken lower rail. -/
namespace MuThree.BinaryGeometry.Census
open BinaryRail BinaryRail.Orientations MuThree.BinaryGeometry.Cells MuThree.BinaryGeometry.Numbering
open MuThree.BinaryGeometry.Incidence MuThree.BinaryGeometry.Fitting
open MuThree.BinaryGeometry.Schedule MuThree.BinaryGeometry.Pieces MuThree.BinaryGeometry.Traversal
open MuThree.BinaryGeometry.Fields MuThree.BinaryGeometry.Reconstruction MuThree.BinaryGeometry.Coordinates

def shiftPrefix {u v : List Move} (e : u=v) (r : Prefix u) : Prefix v := e ▸ r

@[simp] theorem shift_back {u v : List Move} (e : u=v) (r : Prefix u) :
    shiftPrefix e.symm (shiftPrefix e r)=r := by cases e; rfl

@[simp] theorem shift_valid {u v : List Move} (e : u=v) (r : Prefix u) :
    (shiftPrefix e r).Valid ↔ r.Valid := by cases e; rfl

def raw {us : List Move} (s : Assignment us.reverse) :=
  shiftPrefix (List.reverse_reverse us) s.rails

theorem raw_of (p : Layout) (ts : List Tag) (a : Arrows) :
    raw (assignmentOf p ts a)=readPrefix p a ts := by
  exact shift_back (List.reverse_reverse _).symm _

theorem raw_ext {us : List Move} {s t : Assignment us.reverse}
    (pr : raw s=raw t) (q : s.capRails=t.capRails) (c : s.capBits=t.capBits) : s=t := by
  have same (r : Prefix us.reverse.reverse) :
      shiftPrefix (List.reverse_reverse us).symm (shiftPrefix (List.reverse_reverse us) r)=r := shift_back _ _
  have eq := congrArg (shiftPrefix (List.reverse_reverse us).symm) pr
  simp only [raw,same] at eq
  cases s; cases t; simp_all

private theorem phase_back (w : List Move) (t : Tag) : t∈backwards w ↔ validTag (ofWord w) t := by
  simpa [backwards] using phase_iff w t

private theorem canonical_inj (w : List Move) (a b : Arrows)
    (same : assignmentOf (ofWord w) (backwards w) a=assignmentOf (ofWord w) (backwards w) b) :
    Agrees (ofWord w) a b := by
  let p := ofWord w
  let ts := backwards w
  have pr := congrArg raw same
  simp only [raw_of,←eval_record] at pr
  obtain ⟨left,onList⟩ := (eval_eq (record p a) (record p b) ts).mp pr
  have right : (record p a).right=(record p b).right := Field.ext (congrArg Assignment.capRails same) (congrArg Assignment.capBits same)
  have written := write_congr p _ _ left right (fun t ht => onList _ ((phase_back w t).mpr ht))
  exact fun n h => (write_record p a n h).symm.trans ((written n h).trans (write_record p b n h))

private theorem canonical_agrees (w : List Move) {a b : Arrows} (same : Agrees (ofWord w) a b) :
    assignmentOf (ofWord w) (backwards w) a=assignmentOf (ofWord w) (backwards w) b := by
  obtain ⟨left,right,ph⟩ := records_agree same
  apply raw_ext
  · rw [raw_of,raw_of,←eval_record,←eval_record,eval_eq]
    exact ⟨left,fun t hm => ph t ((phase_back w t).mp hm)⟩
  · exact congrArg Field.ports right
  · exact congrArg Field.bits right

private theorem canonical_surj (w : List Move)
    (s : Assignment (((backwards w).map Tag.move).reverse)) (valid : s.Valid) :
    ∃ a : Edge (ofWord w) → Bool, assignmentOf (ofWord w) (backwards w) (total (ofWord w) a)=s := by
  let p := ofWord w
  let ts := backwards w
  have nd : ts.Nodup := by
    change (tags 0 (heights w)).reverse.Pairwise (· ≠ ·)
    apply List.pairwise_reverse.mpr
    exact (tags_nodup 0 (heights w)).imp (fun h => Ne.symm h)
  obtain ⟨d,hr,hfinal⟩ := represent ts nd (raw s) ⟨s.capRails,s.capBits⟩
  have small : d.right.bits<64 := by rw [hfinal]; exact valid.2
  have pref : (eval d ts).Valid := by rw [hr]; exact (shift_valid _ _).mpr valid.1
  let a := write p d
  refine ⟨fun e => a (forget e),(canonical_agrees w (total_agrees p a)).trans ?_⟩
  apply raw_ext
  · rw [raw_of,←hr]
    exact prefix_inverse p d (walk_word w) (fun t h => (phase_back w t).mp h) pref
  · exact congrArg Field.ports ((right_write p d small).trans hfinal)
  · exact congrArg Field.bits ((right_write p d small).trans hfinal)

theorem orig (w : List Move) : ((backwards w).map Tag.move).reverse=w := by simp [back_moves]

def changeWord {u v : List Move} (e : u=v) (s : Assignment u) : Assignment v := e ▸ s

@[simp] theorem back_change {u v : List Move} (e : u=v) (s : Assignment u) :
    changeWord e.symm (changeWord e s)=s := by cases e; rfl

@[simp] theorem fits_change {u v : List Move} (e : u=v) (s : Assignment u) :
    (changeWord e s).Fits ↔ s.Fits := by cases e; rfl

/-- Collect the directions of each actual web edge into a transfer assignment. -/
noncomputable def encode (w : List Move) (φ : IncidenceOrientation (ofWord w)) : Assignment w :=
  changeWord (orig w) (assignmentOf (ofWord w) (backwards w) (total (ofWord w) (read _ φ)))

theorem encode_levels (w : List Move) (φ : IncidenceOrientation (ofWord w)) :
    ActualLevels _ φ ↔ (encode w φ).Fits := by
  rw [levels_in_coordinates,encode,fits_change,←read_fits]
  exact ⟨fun all k hk => all ⟨k,hk⟩,fun all k => all k.val k.property⟩

theorem encode_injective (w : List Move) (φ ψ : IncidenceOrientation (ofWord w))
    (equal : encode w φ=encode w ψ) : φ=ψ := by
  have e := congrArg (changeWord (orig w).symm) equal
  simp only [encode,back_change] at e
  have eq := canonical_inj _ _ _ e
  have numbered : read _ φ=read _ ψ := by
    funext k
    have hv : nameValid (ofWord w) (forget k) := by cases k with | inl k | inr k => exact k.property
    simpa only [total_forget] using eq (forget k) hv
  exact (realize_read _ φ).symm.trans ((congrArg (realize _) numbered).trans (realize_read _ ψ))

theorem encode_surjective (w : List Move) (s : Assignment w) (fit : s.Fits) :
    ∃ φ : IncidenceOrientation (ofWord w), ActualLevels _ φ ∧ encode w φ=s := by
  let t := changeWord (orig w).symm s
  have hfit : t.Fits := (fits_change _ _).mpr fit
  have valid := ((level_fits_iff _).mpr hfit).1
  obtain ⟨a,eq⟩ := canonical_surj w t valid
  have caught : encode w (realize _ a)=s := by
    unfold encode
    rw [read_realize,eq]
    exact back_change (orig w).symm s
  exact ⟨realize _ a,(encode_levels w _).mpr (caught ▸ fit),caught⟩

/-- The listed histories distinguish every fitting physical orientation and
exhaust them for all words. The list length is the manuscript's prescribed
integer when the construction uses that integer's binary word. -/
theorem sewn_orientation_census (n : Nat) (hn : 4≤n) :
    let w := wordFor n
    ∃ census : List History, census.Nodup ∧ census.length=n ∧
      (∀ φ : IncidenceOrientation (ofWord w), ActualLevels _ φ → (encode w φ).restrict∈census) ∧
      (∀ h∈census, ∃ φ : IncidenceOrientation (ofWord w), ActualLevels _ φ ∧ (encode w φ).restrict=h ∧
        ∀ ψ : IncidenceOrientation (ofWord w), ActualLevels _ ψ → (encode w ψ).restrict=h → ψ=φ) := by
  let w := wordFor n
  obtain ⟨l,nd,len,all,unique⟩ := binary_orientation_census n hn
  refine ⟨l,nd,len,fun φ hφ => all _ ((encode_levels w φ).mp hφ),?_⟩
  intro h hh
  obtain ⟨s,fit,hs,only⟩ := unique h hh
  obtain ⟨φ,hφ,eq⟩ := encode_surjective w s fit
  refine ⟨φ,hφ,by rw [eq,hs],?_⟩
  intro ψ hψ hres
  exact encode_injective w _ _ ((only _ ((encode_levels w ψ).mp hψ) hres).trans eq.symm)

open MuThree.BinaryGeometry.Matching MuThree.BinaryGeometry.Selected MuThree.BinaryGeometry.WebFaces
open MuThree.BinaryGeometry.Expansion MuThree.BinaryGeometry.Marked MuThree.BinaryGeometry.Disk

/-- The finite census lists the physical orientations themselves. The face
condition is identified by the actual face permutation of the expanded web,
and the same construction determines the matching on its surviving legs. -/
theorem binary_web_census_and_matching (n : Nat) (hn : 4≤n) :
    let p := ofWord (wordFor n)
    (∃ os : List (IncidenceOrientation p), os.Nodup ∧ os.length=n ∧
      ∀ φ, φ∈os ↔ ActualLevels p φ) ∧
    (∀ s x, webLabel p s = .selected x ↔ Orbit (boundaryStep (binary p) (marks p)) s (representative p x)) ∧
    (∀ e : MaterialEdge p, ¬erased e ↔ ∃ l, boundaryLeg e=some l) ∧
    (∀ l k : Leg p, (l.1=k.1 ∧ l≠k) ↔ k=matching l) := by
  classical
  let w := wordFor n
  let p := ofWord w
  refine ⟨?_,selected_orbit_iff _,surviving_iff_leg,forced_reduced_matching⟩
  obtain ⟨l,nd,len,onto,fib⟩ := sewn_orientation_census n hn
  let pick (h : {h // h∈l}) : IncidenceOrientation p := Classical.choose (fib h.val h.property)
  have cert (h : {h // h∈l}) : ActualLevels p (pick h) ∧ (encode w (pick h)).restrict=h.val ∧
      ∀ ψ : IncidenceOrientation p, ActualLevels p ψ → (encode w ψ).restrict=h.val → ψ=pick h :=
    Classical.choose_spec (fib h.val h.property)
  refine ⟨l.attach.map pick,?_,by simpa using len,?_⟩
  · apply List.pairwise_map.mpr
    have diff : l.attach.Pairwise (fun a b => a.val≠b.val) := List.pairwise_map.mp (by
      simpa only [List.attach_map_subtype_val] using nd : (l.attach.map Subtype.val).Nodup)
    exact diff.imp fun {a b} hv eq => hv ((cert a).2.1.symm.trans ((congrArg (fun φ => (encode w φ).restrict) eq).trans (cert b).2.1))
  · intro φ
    constructor
    · intro hm
      obtain ⟨h,_,rfl⟩ := List.mem_map.mp hm
      exact (cert h).1
    · intro ok
      let h : {h // h∈l} := ⟨(encode w φ).restrict,onto φ ok⟩
      exact List.mem_map.mpr ⟨h,List.mem_attach _ _,((cert h).2.2 φ ok rfl).symm⟩

end MuThree.BinaryGeometry.Census
