import MuThree.AffineKostka

/-! §3F.4. Incidence counting on a connected plane web. Each edge has two
darts. Terminal edges occupy the first b edge indices. The nonempty bounded
disk face of a red graph excludes the isolated boundary-to-boundary arc. -/
namespace MuThree.OrdinaryPlanar

abbrev Dart := Nat×Bool
def darts (n : Nat) := (List.range n).flatMap fun e=>[(e,false),(e,true)]
def boundaryTips (b : Nat) : List Dart := (List.range b).map (fun i=>(i,false))

theorem darts_length (n : Nat) : (darts n).length=2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [darts,List.range_succ,List.flatMap_append] at *;omega

theorem darts_mem {n : Nat} {d : Dart} : d∈darts n ↔ d.1<n := by
  obtain ⟨e,b⟩ := d
  cases b <;> simp [darts] <;> exact ⟨fun ⟨v,h,e⟩=>e ▸ h,fun h=>⟨_,h,rfl⟩⟩

theorem darts_unique (n : Nat) : (darts n).Nodup := by
  induction n with
  | zero => simp [darts]
  | succ n ih =>
    change ((List.range (n+1)).flatMap _).Nodup
    rw [List.range_succ,List.flatMap_append]
    apply List.nodup_append.mpr
    refine ⟨ih,by simp,?_⟩
    intro d hd e he eq
    have lt := darts_mem.mp hd
    have last : e.1=n := by simp at he;rcases he with rfl|rfl <;> rfl
    rw [eq,last] at lt;omega

/-- Vertex stars, face walks, and Euler characteristic of a finite connected
plane map with univalent boundary and trivalent interior. Stars and walks
contain individual *darts*, so repeated edges of an outer walk contribute
with multiplicity. The boundary-edge placement designates the outer face.
The Euler law is the usual connected genus-zero map identity V−E+F=2. -/
structure Web where
  legs : Nat
  internalEdges : Nat
  interiorVertices : Nat
  stars : List (List Dart)
  bounded : List (List Dart)
  outer : List Dart
  star_count : stars.length=interiorVertices
  trivalent : ∀s∈stars,s.length=3
  cover_stars : ((boundaryTips legs)++stars.flatten).Perm (darts (legs+internalEdges))
  cover_faces : (outer++bounded.flatten).Perm (darts (legs+internalEdges))
  boundary : ∀d∈darts legs,d∈outer
  nonElliptic : ∀f∈bounded, ∃k,3≤k ∧ f.length=2*k
  euler : (interiorVertices+legs)+(bounded.length+1)=(legs+internalEdges)+2

def half (f : List Dart) := f.length/2

def excess : List (List Dart)→Nat
  | [] => 0
  | f::fs => half f-3+excess fs

private theorem face_sum (W : Web) (fs : List (List Dart)) (valid : ∀f∈fs, f∈W.bounded) :
    fs.flatten.length=2*excess fs+6*fs.length := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨k,large,len⟩ := W.nonElliptic f (valid f (by simp))
    have h := ih (fun x hx=>valid x (List.mem_cons_of_mem _ hx))
    simp only [List.flatten_cons,List.length_append,List.length_cons,excess,half,len,h];omega

private theorem all_stars (W : Web) : W.stars.flatten.length=3*W.interiorVertices := by
  have aux (ss : List (List Dart)) (inc : ∀s∈ss,s∈W.stars) : ss.flatten.length=3*ss.length := by
    induction ss with
    | nil => rfl
    | cons s ss ih => simp [W.trivalent s (inc _ (by simp)),ih (fun v hv=>inc _ (List.mem_cons_of_mem _ hv))];omega
  simpa [W.star_count] using aux W.stars (fun _ h=>h)

/-- Euler/trivalence bound used in (3F.4). In particular the exterior walk
has at least two darts per leg. -/
theorem euler_excess (W : Web) : 2*excess W.bounded+6+W.outer.length=4*W.legs ∧
    excess W.bounded+3≤W.legs := by
  have stars := W.cover_stars.length_eq
  have faces := W.cover_faces.length_eq
  have exterior := MuThree.Affine.nodup_subset_length (darts_unique W.legs) W.boundary
  rw [darts_length] at exterior
  rw [List.length_append,all_stars,darts_length] at stars
  simp only [boundaryTips,List.length_map,List.length_range] at stars
  rw [List.length_append,face_sum W _ (fun _ h=>h),darts_length] at faces
  have eq := W.euler
  omega

private theorem sum_remove {α : Type} [DecidableEq α] (w : α→Nat) (xs : List α) (x : α) (hx : x∈xs) :
    ((xs.erase x).map w).sum + w x=(xs.map w).sum := by
  have p := (List.perm_cons_erase hx).map w
  have same {a b : List Nat} (h : a.Perm b) : a.sum=b.sum := by
    induction h with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp;omega
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  have e := same p
  simp at e
  omega

theorem sum_subset {α : Type} [DecidableEq α] (w : α→Nat) {xs ys : List α} (unique : xs.Nodup)
    (subset : ∀x∈xs,x∈ys) : (xs.map w).sum≤(ys.map w).sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have d := List.nodup_cons.mp unique
    have hit := subset x (by simp)
    have er := sum_remove w ys x hit
    have t := ih d.2 (ys:=ys.erase x) (fun z hz=>(List.mem_erase_of_ne (show z≠x from fun e=>d.1 (e ▸ hz))).mpr
      (subset _ (List.mem_cons_of_mem _ hz)))
    simp;omega

theorem excess_map (fs : List (List Dart)) : excess fs=(fs.map (fun f=>half f-3)).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [excess,ih]

end MuThree.OrdinaryPlanar
