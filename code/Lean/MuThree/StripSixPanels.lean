import MuThree.StripSixDegree
import MuThree.StripSixSoundness
import MuThree.StripAxialLocality
import MuThree.RibbonSlicing

/-! Evaluation in a planar exterior. Each reduction uses actual cyclic
graph surgery with both smoothings, and each sewing matches six ordered
ports. The laws are stated uniformly for arbitrary diagrams and tails. -/
set_option Elab.async false
namespace MuThree.StripSix
open MuThree.StripAxial MuThree.Double.Diagram MuThree.RibbonSlicing

abbrev Panel := Nat × Graph
abbrev Scalar := Int → Int

def options : List (Option Bool) := [none,some false,some true]
theorem all_options (x : Option Bool) : x∈options := by
  cases x with | none=>decide | some b=>cases b <;> decide

def graph (c : Chart) := (doubled c).getD #[]
private theorem actualGraphs :
    options.all (fun w=>options.all (fun e=>(doubled ⟨w,e⟩).isSome))=true := by native_decide
theorem actual_graph (c : Chart) : doubled c=some (graph c) := by
  obtain ⟨w,e⟩:=c
  have h:=List.all_eq_true.mp (List.all_eq_true.mp actualGraphs w (all_options w)) e (all_options e)
  cases val:doubled ⟨w,e⟩ with
  | none=>simp [val] at h
  | some a=>simp [graph,val]

def ports (e : Option Bool) := if e.isSome then 6 else 0
def panel (c : Chart) : Panel := (ports c.east,graph c)
def statePanel (b : Nat) (i : S) : Panel := (b,if b=0 then #[] else basis[i.val]!)
def tailPanels (b : Bool) : List Bool→List Panel
  | []=>[panel ⟨some b,none⟩]
  | a::xs=>panel ⟨some b,some a⟩::tailPanels a xs
def panels : List Bool→List Panel
  | []=>[panel ⟨none,none⟩]
  | a::xs=>panel ⟨none,some a⟩::tailPanels a xs

structure Grafted (i:S) (b:Nat) (piece:Graph) (t:Table) : Prop where
  certificate : ∃g k u,plugSix basis[i.val]! piece b=some (g,k) ∧ SkeinDerivation b g u ∧ t=circles u k

private theorem isPresent {α β : Type} {f:α→β} {x:Option α} {y:β}
    (h:x.map f=some y) : ∃v,x=some v := by cases x <;> simp_all

theorem cap_certificate (e : Option Bool) :
    ∃t,cap ⟨none,e⟩=some t ∧ SkeinDerivation (ports e) (graph ⟨none,e⟩) t := by
  have h:∃t,cap ⟨none,e⟩=some t:=by
    cases e with
    | none=>exact isPresent axial_table_reductions.1
    | some b=>exact isPresent ((axial_table_reductions.2 b).1)
  obtain ⟨t,v⟩:=h
  refine ⟨t,v,reduce_derivation ?_⟩
  simpa [cap,actual_graph,numPorts,ports] using v

theorem advance_certificate (b : Bool) (e : Option Bool) (i:S) :
    ∃t,advance ⟨some b,e⟩ i=some t ∧ Grafted i (ports e) (graph ⟨some b,e⟩) t := by
  have h:∃t,advance ⟨some b,e⟩ i=some t:=by
    have u:=(axial_table_reductions.2 b).2 i
    cases e with
    | none=>exact isPresent u.1
    | some a=>exact isPresent (u.2 a)
  obtain ⟨t,v⟩:=h
  refine ⟨t,v,?_⟩
  simp only [advance,actual_graph,Option.bind_some] at v
  change (do
    let (g,k) ← plugSix basis[i.val]! (graph ⟨some b,e⟩) (ports e)
    return circles (← reduce (ports e) g) k)=some t at v
  cases plug : plugSix basis[i.val]! (graph ⟨some b,e⟩) (ports e) with
  | none=>simp [plug] at v
  | some a=>
    obtain ⟨g,k⟩:=a
    cases close : reduce (ports e) g with
    | none=>simp [plug,close] at v
    | some u=>exact ⟨g,k,u,plug,reduce_derivation close,by simpa [plug,close] using v.symm⟩

/-- Planar isotopy through a certified cut, Kuperberg's linear local
relations in an arbitrary exterior, and the value of the empty web. No
law singles out a flower, a marking, a degree or a tabulated entry. -/
structure PlanarRules where
  closed {D : Type} : (D→D)→(D→D)→Scalar
  eval : List Panel→Scalar
  cut {D L : Type} {edge cycle:D→D} {id:D→L} {ss} (h:Cut edge cycle id ss) :
    closed edge cycle=eval (ss.map (fun s=>(s.east,s.graph)))
  reduce {b g t} (tail:List Panel) : SkeinDerivation b g t →
    eval ((b,g)::tail)=physical (serialize t) (fun i=>eval (statePanel b i::tail))
  join {b i g t} (tail:List Panel) : Grafted i b g t →
    eval (statePanel 6 i::(b,g)::tail)=physical (serialize t) (fun j=>eval (statePanel b j::tail))
  empty : eval [(0,#[])]=fun d=>if d=0 then 1 else 0

private theorem tail_eval (F:PlanarRules) (b:Bool) (ms:List Bool) (i:S) :
    F.eval (statePanel 6 i::tailPanels b ms)=sourceTail b ms i := by
  induction ms generalizing b i with
  | nil=>
    obtain ⟨t,ok,cert⟩:=advance_certificate b none i
    have rule:=F.join [] cert
    change F.eval (statePanel 6 i::tailPanels b [])=physical (serialize t) (fun _=>F.eval [(0,#[])]) at rule
    rw [rule,F.empty]
    simp only [sourceTail,obtained,ok,Option.map_some,Option.getD_some]
    rfl
  | cons a ms ih=>
    obtain ⟨t,ok,cert⟩:=advance_certificate b (some a) i
    have rule:=F.join (tailPanels a ms) cert
    change F.eval (statePanel 6 i::tailPanels b (a::ms))=physical (serialize t) (fun j=>F.eval (statePanel 6 j::tailPanels a ms)) at rule
    rw [rule,funext (ih a)]
    simp only [sourceTail,obtained,ok,Option.map_some,Option.getD_some]

theorem sewn_bracket (F:PlanarRules) (ms:List Bool) :
    F.eval (panels ms)=sourceBracket ms := by
  cases ms with
  | nil=>
    obtain ⟨t,ok,cert⟩:=cap_certificate none
    have rule:=F.reduce [] cert
    change F.eval (panels [])=physical (serialize t) (fun _=>F.eval [(0,#[])]) at rule
    rw [rule,F.empty]
    simp only [sourceBracket,obtained,ok,Option.map_some,Option.getD_some]
    rfl
  | cons b ms=>
    obtain ⟨t,ok,cert⟩:=cap_certificate (some b)
    have rule:=F.reduce (tailPanels b ms) cert
    change F.eval (panels (b::ms))=physical (serialize t) (fun j=>F.eval (statePanel 6 j::tailPanels b ms)) at rule
    rw [rule,funext (tail_eval F b ms)]
    simp only [sourceBracket,obtained,ok,Option.map_some,Option.getD_some]

end MuThree.StripSix
