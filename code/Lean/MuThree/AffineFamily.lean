import MuThree.AffinePaired

namespace MuThree.Affine

/-! An explicit uniform lower bound at the first cutoff of Theorem 1E.3.
Fixing the first free pair down loses at most one bit per row. The remaining
triangular(m-3) bits give distinct tableaux, all at the same top charge. -/
private theorem triangular_index {n k : Nat} (hk : k < triangular n) :
    ∃ u < n, ∃ v ≤ u, k = triangular u + v := by
  induction n with
  | zero => simp [triangular] at hk
  | succ n ih =>
    by_cases small : k<triangular n
    · obtain ⟨u,hu,v,hv,h⟩ := ih small
      exact ⟨u,by omega,v,hv,h⟩
    · simp only [triangular] at hk
      exact ⟨n,by omega,k-triangular n,by omega,by omega⟩

def middleBits (m : Nat) (bits : Fin (triangular (m-3)) → Bool) (i r : Nat) : Bool :=
  let index := triangular (i/2-4) + (r-5)/2
  if h : index < triangular (m-3) then bits ⟨index,h⟩ else true

def topWalk (m : Nat) (bits : Fin (triangular (m-3)) → Bool) : RoundingWalks :=
  paired (forceFirstDown (middleBits m bits))

/-- Only the existing entries of the first N triangular rows are retained. -/
abbrev PatternEntries (m : Nat) := (i : Fin (2*m+2)) → Fin i.val → Int

def entriesOf (m : Nat) (w : RoundingWalks) : PatternEntries m :=
  fun i r => entry m w i.val r.val

theorem top_entries_injective (m : Nat) (a b : Fin (triangular (m-3)) → Bool)
    (equal : entriesOf m (topWalk m a) = entriesOf m (topWalk m b)) : a=b := by
  funext k
  obtain ⟨u,hu,v,hv,offset⟩ := triangular_index k.isLt
  let i := 2*(u+4)
  let r := 2*v+5
  have inside₁ : i < 2*m+2 := by dsimp [i]; omega
  have inside₂ : r+1<i := by dsimp [i,r]; omega
  have coincide (j : Nat) (hj : j<r) :
      entry m (topWalk m a) i j = entry m (topWalk m b) i j :=
    congrFun (congrFun equal ⟨i,inside₁⟩) ⟨j,by change j<i; omega⟩
  have e := paired_injective_on_free m (forceFirstDown (middleBits m a)) (forceFirstDown (middleBits m b))
    (i:=i) (r:=r) (by dsimp [i]; omega) (by dsimp [r]; omega)
    (by dsimp [r]; omega) inside₂ coincide
  have x : i/2-4=u := by dsimp [i]; omega
  have y : (r-5)/2=v := by dsimp [r]; omega
  have rn : r ≠ 3 := by dsimp [r]; omega
  simpa only [forceFirstDown,if_neg rn,middleBits,x,y,←offset,dif_pos k.isLt] using e

def prepend {n : Nat} (b : Bool) (tail : Fin n → Bool) (x : Fin (n+1)) : Bool :=
  Fin.cases b tail x

def bitWords : (n : Nat) → List (Fin n → Bool)
  | 0 => [Fin.elim0]
  | n+1 => (bitWords n).map (prepend false) ++ (bitWords n).map (prepend true)

theorem bitWords_length (n : Nat) : (bitWords n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bitWords,ih,Nat.pow_succ]; omega

private theorem prepend_injective {n : Nat} (b : Bool) {f g : Fin n → Bool}
    (h : prepend b f = prepend b g) : f = g := by
  funext j
  exact congrFun h j.succ

theorem bitWords_nodup (n : Nat) : (bitWords n).Nodup := by
  induction n with
  | zero => simp [bitWords]
  | succ n ih =>
    apply List.nodup_append.mpr
    refine ⟨?_,?_,?_⟩
    · apply List.pairwise_map.mpr
      exact ih.imp fun ne h => ne (prepend_injective _ h)
    · apply List.pairwise_map.mpr
      exact ih.imp fun ne h => ne (prepend_injective _ h)
    · intro f hf g hg eq
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hg
      have h := congrFun eq 0
      simp [prepend] at h

def topFamily (m : Nat) : List (PatternEntries m) :=
  (bitWords (triangular (m-3))).map fun bits => entriesOf m (topWalk m bits)

/-- Explicitly many pairwise different patterns, with a complete cyclic
scan of the claimed top charge for each pattern. -/
theorem top_family_certificate (m : Nat) (hm : 2≤m) :
    (topFamily m).length = 2^triangular (m-3) ∧ (topFamily m).Nodup ∧
      ∀ T ∈ topFamily m, ∃ w : RoundingWalks,
        T = entriesOf m w ∧
        ChargeScan m w 1 (occurrences m w 1 (2*m+1)) (2*m) (m*(m-1)+(m-2)^2) := by
  refine ⟨by simp [topFamily,bitWords_length],?_,?_⟩
  · apply List.pairwise_map.mpr
    exact (bitWords_nodup _).imp fun ne h => ne (top_entries_injective m _ _ h)
  · intro T hT
    obtain ⟨bits,_,rfl⟩ := List.mem_map.mp hT
    let w := topWalk m bits
    obtain ⟨cost,hc⟩ := scan_exists m hm w (i:=1) (n:=2*m) (by omega) (by omega)
      (occurrences m w 1 (2*m+1)) (List.Perm.refl _)
    have score := forced_top_charge m hm (middleBits m bits) hc
    exact ⟨w,rfl,score ▸ hc⟩

end MuThree.Affine
