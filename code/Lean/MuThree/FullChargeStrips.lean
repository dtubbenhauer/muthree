import MuThree.FullCharges

/-! Completeness and uniqueness of the horizontal strips in the full
Kostka–Foulkes calculation of Example 7C.3. -/
namespace MuThree.Affine.FullCharges

/-- Mathematical row-by-row description: the new entry lies between the
old entry and the preceding old entry, spending exactly its increase.
At the last row all remaining boxes form the new last part. -/
def Horizontal : List Nat → Nat → Nat → List Nat → Prop
  | [],cap,k,v => k≤cap ∧ v=if k=0 then [] else [k]
  | _::_,_,_,[] => False
  | b::bs,cap,k,u::us => b≤u ∧ u≤cap ∧ u-b≤k ∧ Horizontal bs b (k-(u-b)) us

theorem strip_membership (bs : List Nat) (cap k : Nat) (v : List Nat) :
    v∈strips bs cap k ↔ Horizontal bs cap k v := by
  induction bs generalizing cap k v with
  | nil =>
    by_cases h:k≤cap <;> simp [strips,Horizontal,h]
  | cons b bs ih =>
    cases v with
    | nil =>
      by_cases h:b≤cap <;> simp [strips,h,Horizontal]
    | cons u us =>
      by_cases h:b≤cap
      · simp only [strips,if_pos h,List.mem_flatMap,List.mem_range,List.mem_map,
          List.cons.injEq,Horizontal]
        constructor
        · rintro ⟨j,capj,t,mem,eq,rfl⟩
          subst u
          have m:= (ih _ _ _).mp mem
          simpa [Nat.add_sub_cancel_left] using
            (show b≤b+j ∧ b+j≤cap ∧ j≤k ∧ Horizontal bs b (k-j) t from ⟨by omega,by omega,by omega,m⟩)
        · rintro ⟨lo,hi,cost,ok⟩
          exact ⟨u-b,by omega,us,(ih _ _ _).mpr ok,by omega,rfl⟩
      · simp [strips,h,Horizontal]
        omega

theorem strips_nodup (bs : List Nat) (cap k : Nat) : (strips bs cap k).Nodup := by
  induction bs generalizing cap k with
  | nil=>by_cases h:k≤cap <;> simp [strips,h]
  | cons b bs ih=>
    by_cases h:b≤cap
    · simp only [strips,if_pos h]
      apply List.pairwise_flatMap.mpr
      constructor
      · intro j _
        apply List.pairwise_map.mpr
        exact (ih _ _).imp (fun ne eq=>ne (List.cons.inj eq).2)
      · apply List.nodup_range.imp
        intro i j ne x hx y hy same
        obtain ⟨a,_,rfl⟩:=List.mem_map.mp hx
        obtain ⟨b',_,rfl⟩:=List.mem_map.mp hy
        exact ne (Nat.add_left_cancel (List.cons.inj same).1)
    · simp [strips,h]

end MuThree.Affine.FullCharges
