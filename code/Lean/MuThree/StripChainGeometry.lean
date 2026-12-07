import Std

/-! Locality of the axial chain in §3A (lines 938 onwards) and the
three-strand cuts of Appendix C. The abscissae here are exactly those of
double_transfer.honeycomb. A tile has abscissa 9(a+b) at axial center (a,b);
its six corner offsets follow by averaging its center with consecutive
neighbors. Cuts are at abscissa 18j+7. -/
namespace MuThree.StripChainGeometry

abbrev Point := Int × Int

def directions : List Point := [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def offsets := (0,0)::directions

def center (p : Point) : Int := 9*(p.1+p.2)
def arrow (j : Fin 6) : Point := directions[j.val]!
def cornerOffset (j : Fin 6) :=
  (center (arrow j) + center (arrow ⟨(j.val+5)%6,by omega⟩))/3

theorem corner_offsets : ∀ j : Fin 6, -6 ≤ cornerOffset j ∧ cornerOffset j ≤ 6 := by decide

def tileInFlower (k : Int) (p : Point) := (p.1-k,p.2-k) ∈ offsets
def inChain (n : Nat) (p : Point) := ∃ k : Nat, k<n ∧ tileInFlower k p
def inBand (i : Int) (x : Int) := 18*i-11<x ∧ x<18*i+7

theorem center_range (k : Int) (p : Point) (h : tileInFlower k p) :
    18*k-9≤center p ∧ center p≤18*k+9 := by
  simp [tileInFlower,offsets,directions] at h
  unfold center; rcases h with h|h|h|h|h|h|h <;> omega

/-- At any vertex of any tile in the cut piece about flower i, only the
three centers i−1,i,i+1 can contribute an incident tile. This covers the
unbounded chain length and every integral vertex of the cut graph. -/
theorem nearest_centers (k i : Int) (p : Point) (j : Fin 6)
    (near : tileInFlower k p) (band : inBand i (center p+cornerOffset j)) :
    i-1≤k ∧ k≤i+1 := by
  have c := center_range k p near
  have v := corner_offsets j
  unfold inBand at band; omega

/-- In particular the valencies and local ordinary sides are computed in
the three-flower sample: for every tile incident to a vertex in the band
the full-chain membership test agrees with the three-center test. -/
theorem three_centers_suffice (n : Nat) (i : Int) (p : Point) (j : Fin 6)
    (band : inBand i (center p+cornerOffset j)) :
    inChain n p ↔ ∃ k : Nat, k<n ∧ i-1≤(k:Int) ∧ (k:Int)≤i+1 ∧ tileInFlower k p := by
  constructor
  · rintro ⟨k,hk,h⟩
    obtain ⟨a,b⟩:=nearest_centers k i p j h band
    exact ⟨k,hk,a,b,h⟩
  · rintro ⟨k,hk,_,_,h⟩; exact ⟨k,hk,h⟩

def translate (j : Int) (p : Point) : Point := (p.1+j,p.2+j)
theorem translate_center (j : Int) (p : Point) : center (translate j p)=center p+18*j := by
  unfold translate center; omega
theorem translate_tile (k j : Int) (p : Point) :
    tileInFlower (k+j) (translate j p) ↔ tileInFlower k p := by
  unfold tileInFlower translate
  simp only [show ∀ a : Int,a+j-(k+j)=a-k by omega]

/-- A marked side belongs to axial tile (k,k+1) or (k+1,k).
Its endpoints, its two subdivision vertices, and its pendant attachment
points all lie between the extreme corners of that tile. If the side
meets the band, no join other than its two adjacent joins is involved. -/
theorem adjacent_marks (k i x : Int)
    (span : 18*k+9-6≤x ∧ x≤18*k+9+6) (band : inBand i x) :
    k=i-1 ∨ k=i := by
  unfold inBand at band; omega

end MuThree.StripChainGeometry
