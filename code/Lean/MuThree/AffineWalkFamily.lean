import MuThree.AffineWalks
import MuThree.AffineKostka

namespace MuThree.Affine.Walks

private def selected (m : Nat) (rows : List (List Bool)) (i : Nat) : List Bool :=
  rows[m-i/2]?.getD []

private def Active (m i : Nat) := i%2=0 ∧ 4≤i ∧ i≤2*m
private instance (m i : Nat) : Decidable (Active m i) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private theorem selected_data {m h i : Nat} {rows : List (List Bool)} (mem : rows∈families h (m-1))
    (on : Active m i) :
    (selected m rows i).length=i-4 ∧ height (selected m rows i) (i-4)=0 ∧
      ∀ k≤i-4, -(h:Int)≤height (selected m rows i) k ∧ height (selected m rows i) k≤h := by
  obtain ⟨_,_,_⟩ := on
  have p := row_member mem (m-i/2) (by omega)
  have e : 2*((m-1)-1-(m-i/2))=i-4 := by omega
  rw [e] at p
  simpa [selected] using path_data h 0 0 (i-4) p

private def withEnds (i : Nat) (p : List Bool) (r : Nat) : Int :=
  if r=0 ∨ i≤r then 0 else if r=1 ∨ r+1=i then 1 else height p (r-2)

private theorem ends_start (i : Nat) (p : List Bool) : withEnds i p 0=0 := by simp [withEnds]
private theorem ends_finish (i : Nat) (p : List Bool) : withEnds i p i=0 := by simp [withEnds]
private theorem ends_first {i : Nat} (hi : 4≤i) (p : List Bool) : withEnds i p 1=1 := by
  simp [withEnds,show ¬i≤1 by omega]
private theorem ends_penult {i : Nat} (hi : 4≤i) (p : List Bool) : withEnds i p (i-1)=1 := by
  simp only [withEnds]; repeat' split <;> omega
private theorem ends_middle {i r : Nat} (left : 2≤r) (right : r+2≤i) (p : List Bool) :
    withEnds i p r = height p (r-2) := by
  simp [withEnds,show r≠0 by omega,show ¬i≤r by omega,show r≠1 by omega,show r+1≠i by omega]

private theorem ends_step {i r : Nat} (hi : 4≤i) (hr : r<i) (p : List Bool) (len : p.length=i-4)
    (closed : height p (i-4)=0) :
    withEnds i p (r+1)-withEnds i p r=1 ∨ withEnds i p (r+1)-withEnds i p r= -1 := by
  by_cases z : r=0
  · subst r; simp [ends_first hi,ends_start]
  by_cases one : r=1
  · subst r; simp [ends_first hi,ends_middle (r:=2) (by omega) (by omega : 2+2≤i),height_zero]
  by_cases last : r+1=i
  · rw [last,show r=i-1 by omega,ends_finish,ends_penult hi]
    decide
  by_cases near : r+2=i
  · rw [show r+1=i-1 by omega,ends_penult hi,ends_middle (by omega) (by omega),show r-2=i-4 by omega,closed]
    decide
  · rw [ends_middle (by omega) (by omega),ends_middle (by omega) (by omega)]
    have a := next_height p (k:=r-2) (by omega)
    rw [show r+1-2=(r-2)+1 by omega]
    cases q : p[r-2] <;> simp_all [delta]

private def original := paired (fun _ _ => true)
private def assembled (m : Nat) (rows : List (List Bool)) (i r : Nat) :=
  if Active m i then withEnds i (selected m rows i) r else original.height i r

/-- Extend each middle walk by the two forced endpoint pairs. Rows beyond
the shape use harmless paired choices so the infinite indexing is total. -/
def walkPattern (m h : Nat) (rows : List (List Bool)) (mem : rows∈families h (m-1)) : RoundingWalks where
  height := assembled m rows
  start := by intro i; simp only [assembled]; split <;> simp [ends_start,original.start]
  finish := by intro i; simp only [assembled]; split <;> simp [ends_finish,original.finish]
  flat := by
    intro i hi r
    have off : ¬Active m i := by intro h; obtain ⟨_,_,_⟩ := h; omega
    simp [assembled,off,original.flat i hi r]
  step := by
    intro i he r hr
    by_cases on : Active m i
    · have d := selected_data mem on
      simpa [assembled,on] using ends_step on.2.1 hr _ d.1 d.2.1
    · simpa [assembled,on] using original.step i he r hr
  first := by
    intro i hi he
    by_cases on : Active m i
    · simp [assembled,on,ends_first on.2.1]
    · simp [assembled,on,original.first i hi he]
  second := by
    intro i hi he
    by_cases on : Active m i
    · simp [assembled,on,ends_middle (r:=2) (by omega) on.2.1,height_zero]
    · simp [assembled,on,original.second i hi he]
  penult := by
    intro i hi he
    by_cases on : Active m i
    · simp [assembled,on,ends_penult on.2.1]
    · simp [assembled,on,original.penult i hi he]
  antepenult := by
    intro i hi he
    by_cases on : Active m i
    · have hl := on.2.1
      have hd := (selected_data mem on).2.1
      simp [assembled,on,ends_middle (r:=i-2) (by omega) (by omega : i-2+2≤i),
        show i-2-2=i-4 by omega,hd]
    · simp [assembled,on,original.antepenult i hi he]

theorem walkPattern_bound {m h : Nat} (hh : 1≤h) {rows : List (List Bool)}
    (mem : rows∈families h (m-1)) (i : Nat) (r : Nat) (_hr : r≤i) :
    -(h:Int) ≤ (walkPattern m h rows mem).height i r ∧ (walkPattern m h rows mem).height i r ≤ h := by
  simp only [walkPattern,assembled]
  split
  · rename_i on
    simp only [withEnds]
    split
    · omega
    · rename_i un
      split
      · omega
      · rename_i skip
        exact (selected_data mem on).2.2 _ (by omega)
  · simp only [original,paired,pairedHeight]
    repeat' split <;> omega

theorem filling_injective {m h : Nat} (hm : 2≤m) {xs ys : List (List Bool)}
    (hx : xs∈families h (m-1)) (hy : ys∈families h (m-1))
    (eq : filling m (walkPattern m h xs hx) = filling m (walkPattern m h ys hy)) : xs=ys := by
  have entries := filling_recovers m hm _ _ eq
  have lx := rows_length hx
  have ly := rows_length hy
  apply List.ext_getElem (lx.trans ly.symm)
  intro j jx jy
  let i := 2*(m-j)
  have on : Active m i := by unfold Active i; omega
  have dx := selected_data hx on
  have dy := selected_data hy on
  have jidx : m-i/2=j := by dsimp [i]; omega
  have selx : selected m xs i=xs[j] := by simp [selected,jidx,jx]
  have sely : selected m ys i=ys[j] := by simp [selected,jidx,jy]
  rw [←selx,←sely]
  apply height_injective (dx.1.trans dy.1.symm)
  intro k hk
  have hi := on.2.2
  have kh := height_determined m (walkPattern m h xs hx) (walkPattern m h ys hy) (i:=i) (r:=k+2)
    (by omega) (by intro v hv
                   exact congrFun (congrFun entries ⟨i,by omega⟩) ⟨v,by change v<i; omega⟩)
  simpa [walkPattern,assembled,on,ends_middle (r:=k+2) (by omega) (by omega : k+2+2≤i)] using kh

def walkFillings (m h : Nat) : List (Cell m → Nat) :=
  (families h (m-1)).attach.map (fun rows => filling m (walkPattern m h rows.val rows.property))

theorem walk_fillings_cert (m h : Nat) (hm : 2≤m) (hh : 1≤h) :
    (walkFillings m h).length=familySize h (m-1) ∧ (walkFillings m h).Nodup ∧
    ∀ T∈walkFillings m h, ∃ cost ≤ h*(m*(2*m+1)), InChargeClass m T cost := by
  refine ⟨by simp [walkFillings,families_length],?_,?_⟩
  · apply List.pairwise_map.mpr
    have nd := families_nodup h (m-1)
    have nv : ((families h (m-1)).attach.map Subtype.val).Nodup := by simpa using nd
    have att : (families h (m-1)).attach.Nodup := (List.pairwise_map.mp nv).imp (fun ne he => ne (congrArg Subtype.val he))
    exact att.imp fun ne eq => ne (Subtype.ext (filling_injective hm _ _ eq))
  · intro T mem
    obtain ⟨rows,_,rfl⟩ := List.mem_map.mp mem
    let w := walkPattern m h rows.val rows.property
    obtain ⟨cost,scan⟩ := scan_exists m hm w (i:=1) (n:=2*m) (by omega) (by omega)
      (occurrences m w 1 (2*m+1)) (List.Perm.refl _)
    have bound := full_charge_bound m h hm hh w
      (fun i _ r hr => walkPattern_bound hh rows.property i r hr) scan
    refine ⟨cost,bound,filling_range m hm w,filling_rows m hm w,filling_columns m hm w,?_,?_⟩
    · intro i hi ht
      rw [positions_eq m hm w hi ht (Nat.le_refl _),occurrence_length m hm w hi ht]
    · rw [positions_eq m hm w (show 0<1 by omega) (by omega) (Nat.le_refl _)]
      exact scan_of_walk m hm w scan (by omega) (by omega)

end MuThree.Affine.Walks
