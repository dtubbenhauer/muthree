import MuThree.StripSixReduction
import WebReduction.Soundness

/-! The six-state table values admit actual trees of cyclic dart
surgeries. This is the cache invariant of WebReduction.Soundness for
the six-port terminal family used here. -/
set_option Elab.async false
namespace MuThree.StripSix
open MuThree.Double.Diagram (Graph Table Cache Visit chooseFace smooth follow branch quantum circles addTable valid)
def sixTree (b : Nat) : Nat → Graph → Option Table
  | 0,_ => none
  | k+1,g =>
    match chooseFace b g with
    | none => leaf b g
    | some f =>
      let u := branch (sixTree b k) (smooth b g f false)
      if f.length=2 then u.map (quantum · false)
      else do return addTable (←u) (←branch (sixTree b k) (smooth b g f true))

def SixCache (b : Nat) (cache : Cache) := ∀ k g v,
  cache.get? (k,g)=some v → v=sixTree b (k+1) g

private theorem keep (b k : Nat) (g : Graph) (cache : Cache)
    (v : Option Table) (h : SixCache b cache) (equal : v=sixTree b (k+1) g) :
    SixCache b (cache.insert (k,g) v) := by
  intro n a q got
  by_cases e : (k,g)=(n,a)
  · cases e
    simpa [Std.HashMap.getElem?_insert,equal] using got.symm
  · apply h
    simpa [Std.HashMap.getElem?_insert,e] using got

private theorem follow_eq (b k : Nat) (rec : Visit) (ih : ∀ g cache, SixCache b cache →
    (rec g cache).1=sixTree b k g ∧ SixCache b (rec g cache).2)
    (s : Option (Graph × Nat)) (c : Cache) (h : SixCache b c) :
    (follow rec s c).1=branch (sixTree b k) s ∧ SixCache b (follow rec s c).2 := by
  cases s with
  | none => exact ⟨rfl,h⟩
  | some pair =>
    obtain ⟨g,n⟩ := pair
    have z := ih g c h
    simp [follow,branch,z.1,z.2,Option.map_eq_bind,Function.comp_def]

theorem memo_sound (b k : Nat) (g : Graph) (c : Cache) (h : SixCache b c) :
    (memo b k g c).1=sixTree b k g ∧ SixCache b (memo b k g c).2 := by
  induction k generalizing g c with
  | zero => exact ⟨rfl,h⟩
  | succ k ih =>
    cases hit : c.get? (k,g) with
    | some v => exact ⟨by simpa only [memo,hit] using h _ _ _ hit,by simpa only [memo,hit] using h⟩
    | none =>
      have step : (step b g (memo b k) c).1=sixTree b (k+1) g ∧
          SixCache b (step b g (memo b k) c).2 := by
        cases pick : chooseFace b g with
        | none => simpa [sixTree,step,pick] using h
        | some f =>
          have first := follow_eq b k _ ih (smooth b g f false) c h
          by_cases short : f.length=2
          · simp [sixTree,step,pick,short,first.1,first.2]
          · have second := follow_eq b k _ ih (smooth b g f true)
                (follow (memo b k) (smooth b g f false) c).2 first.2
            simp [sixTree,step,pick,short,first.1,second.1,second.2]
      simpa only [memo,hit] using And.intro step.1 (keep _ _ _ _ _ step.2 step.1)

theorem reduce_tree (b : Nat) (g : Graph) (wellFormed : valid b g = true) :
    reduce b g = sixTree b (g.size/3+2) g := by
  rw [reduce,if_pos wellFormed]
  exact (memo_sound _ _ _ _ (by intro k a v h; simp at h)).1


/-- A derivation records every terminal, every digon removal, and both
smoothings of every square. Keeping both branches matters for tied
leading degrees. All graph changes here are on actual cyclic dart lists. -/
inductive SkeinDerivation (b : Nat) : Graph → Table → Prop
  | leaf {g t} : chooseFace b g = none → leaf b g = some t → SkeinDerivation b g t
  | digon {g f g' k t} : chooseFace b g = some f → f.length=2 →
      smooth b g f false=some (g',k) → SkeinDerivation b g' t →
      SkeinDerivation b g (quantum (circles t k) false)
  | square {g f a c i j u v} : chooseFace b g = some f → f.length=4 →
      smooth b g f false=some (a,i) → smooth b g f true=some (c,j) →
      SkeinDerivation b a u → SkeinDerivation b c v → SkeinDerivation b g (addTable (circles u i) (circles v j))

private theorem branches {b : Nat} {g : Graph} {f : List Nat} {o : Bool} {v : Table}
    {next : Graph → Option Table} (success : branch next (smooth b g f o) = some v) :
    ∃ a i u, smooth b g f o=some (a,i) ∧ next a=some u ∧ v=circles u i := by
  cases s : smooth b g f o with
  | none => simp [branch,s] at success
  | some pair =>
    obtain ⟨a,i⟩ := pair
    cases n : next a with
    | none => simp [branch,s,n] at success
    | some u => exact ⟨a,i,u,rfl,n,by simpa [branch,s,n] using success.symm⟩

private theorem four_of_second {b : Nat} {g : Graph} {f : List Nat} {result}
    (h : smooth b g f true=some result) (len : f.length ≠ 2) : f.length=4 := by
  cases f with
  | nil => contradiction
  | cons a f =>
    cases f with
    | nil => contradiction
    | cons b f =>
      cases f with
      | nil => contradiction
      | cons c f =>
        cases f with
        | nil => contradiction
        | cons d f =>
          cases f with | nil => rfl | cons => contradiction

theorem tree_derivation {b k g t} (result : sixTree b k g = some t) : SkeinDerivation b g t := by
  induction k generalizing g t with
  | zero => contradiction
  | succ k ih =>
    cases f : chooseFace b g with
    | none => exact .leaf f (by simpa only [sixTree,f] using result)
    | some face =>
      by_cases len : face.length=2
      · cases u : branch (sixTree b k) (smooth b g face false) with
        | none => simp [sixTree,f,len,u] at result
        | some t₁ =>
          obtain ⟨a,i,v,sm,n,rfl⟩ := branches u
          have := SkeinDerivation.digon f len sm (ih n)
          have e : quantum (circles v i) false=t := by simpa [sixTree,f,len,u] using result
          exact e ▸ this
      · cases u : branch (sixTree b k) (smooth b g face false) with
        | none => simp [sixTree,f,len,u] at result
        | some t₁ =>
          cases v : branch (sixTree b k) (smooth b g face true) with
          | none => simp [sixTree,f,len,u,v] at result
          | some t₂ =>
            obtain ⟨a,i,U,sm,n,rfl⟩ := branches u
            obtain ⟨c,j,V,sn,m,rfl⟩ := branches v
            have := SkeinDerivation.square f (four_of_second sn len) sm sn (ih n) (ih m)
            have e : addTable (circles U i) (circles V j)=t := by simpa [sixTree,f,len,u,v] using result
            exact e ▸ this

theorem reduce_derivation {b g t} (result : reduce b g=some t) : SkeinDerivation b g t := by
  by_cases h : valid b g=true
  · exact tree_derivation ((reduce_tree _ _ h).symm.trans result)
  · simp [reduce,h] at result


end MuThree.StripSix
