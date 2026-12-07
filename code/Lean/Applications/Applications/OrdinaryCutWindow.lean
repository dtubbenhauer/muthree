import Applications.OrdinaryForkRibbon
import MuThree.OrdinaryDualRoutes
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! A clockwise cut orders the actual boundary legs by the uncapped
outside face walk in the axial vertex rotations. Crossing a short
material edge therefore forces the two endpoints of the corresponding
matching arc to occupy adjacent positions in *every* such numbering.
The number of negative weights in its first half is bounded for any cut,
including one inside a matching pair. -/
noncomputable section
namespace MuThree.Application.OrdinaryCutWindow
open OrdinaryMixed OrdinaryNegativeLegs OrdinaryConsecutive OrdinaryDualRoutes
open Finset

variable {ms:List Bool}

inductive Read {ms:List Bool} : Dart ms→Dart ms→Prop where
  | done (a:Dart ms) : Free (turn a)=true → Read a (turn a)
  | pass (a:Dart ms) {b:Dart ms} : Free (turn a)=false → Read (partner (turn a)) b → Read a b

theorem read_unique {a b c:Dart ms} (first:Read a b) (second:Read a c) : b=c := by
  induction first with
  | done a free=>cases second with
                 | done=>rfl
                 | pass _ no _=>simp_all
  | pass a no _ ih=>cases second with
                    | done _ free=>simp_all
                    | pass _ _ path=>exact ih path

private theorem free_other (d:Sector ms) : Free (partner d.val)=true := by
  have ⟨bnd,_,f,_,_⟩:=paired_here (StripAxial.chartAt ms d.val.place) ⟨d.val.index,d.val.valid⟩ d.val.body d.property
  rw [in_slab d.val bnd];exact f

def other (d:Sector ms) : Sector ms := ⟨partner d.val,free_other d⟩
theorem other_twice (d:Sector ms) : other (other d)=d := Subtype.ext (partner_involution _)
theorem around (d:Sector ms) (h:NextBoundary d.val) : Read d.val (other d).val := by
  apply Read.pass _ h.1
  have hit:=Read.done (partner (turn d.val)) (by rw [h.2];exact free_other d)
  rwa [h.2] at hit

def arcs (ms:List Bool) := 3*(ms.length+2)
def legs (ms:List Bool) := 2*arcs ms
abbrev Index (ms:List Bool) := Fin (legs ms)
theorem positive : 0<arcs ms := by unfold arcs;omega

def advance (j:Index ms) : Index ms := if h:j.val+1<legs ms then ⟨j.val+1,h⟩ else ⟨0,by unfold legs;have:=positive (ms:=ms);omega⟩

structure Cut (ms:List Bool) where
  order : Index ms ≃ Sector ms
  clockwise (j) : Read (order j).val (order (advance j)).val

def mate (B:Cut ms) (j:Index ms) := B.order.symm (other (B.order j))
theorem mate_mate (B:Cut ms) (j:Index ms) : mate B (mate B j)=j := by simp [mate,other_twice]
theorem adjacent (B:Cut ms) (j:Index ms) : mate B j=advance j ∨ advance (mate B j)=j := by
  rcases actual_successors (B.order j).val (B.order j).property with first|second
  · left;apply B.order.injective;apply Subtype.ext
    simpa [mate] using read_unique (around _ first) (B.clockwise j)
  · right;apply B.order.injective;apply Subtype.ext
    have p:=around (other (B.order j)) second
    have q:=B.clockwise (mate B j)
    simp only [mate,Equiv.apply_symm_apply] at q ⊢
    simpa only [other_twice] using read_unique q p

def neg (B:Cut ms) (rev:Bool) (j:Index ms) := negative rev (B.order j).val
theorem opposite_sign (B:Cut ms) (rev:Bool) (j:Index ms) : neg B rev (mate B j)=!(neg B rev j) := by
  simpa [neg,mate,other] using (one_end (B.order j).val (B.order j).property).2 rev

def initial (ms:List Bool) := Finset.univ.filter (fun j:Index ms=>j.val<arcs ms)
def twos (B:Cut ms) (rev:Bool) := (initial ms).filter (fun j=>neg B rev j)
def ones (B:Cut ms) (rev:Bool) := (initial ms).filter (fun j=>!(neg B rev j))

theorem initial_card : (initial ms).card=arcs ms := by
  let k:Fin (arcs ms) ↪ Index ms:=Fin.castLEEmb (by unfold legs;omega)
  have h:Finset.univ.map k=initial ms:=by
    ext j;simp only [Finset.mem_map,Finset.mem_univ,true_and,initial,Finset.mem_filter]
    constructor
    · rintro ⟨i,rfl⟩;exact i.isLt
    · intro ok;exact ⟨⟨j.val,ok⟩,Fin.ext rfl⟩
  rw [←h,Finset.card_map,Finset.card_univ,Fintype.card_fin]

private theorem inside (B:Cut ms) (j:Index ms) (nonzero:0<j.val) (notlast:j.val+1<arcs ms) :
    (mate B j).val<arcs ms := by
  have bound:=positive (ms:=ms)
  rcases adjacent B j with h|h
  · rw [h];simp only [advance];split <;> omega
  · by_cases hi:(mate B j).val+1<legs ms
    · have eq:=congrArg Fin.val h;simp only [advance,dif_pos hi] at eq;omega
    · have eq:=congrArg Fin.val h;simp only [advance,dif_neg hi] at eq;omega

theorem half_count (B:Cut ms) (rev:Bool) :
    2*(twos B rev).card≤arcs ms+2 := by
  classical
  let small:=(twos B rev).filter (fun j=>0<j.val ∧ j.val+1<arcs ms)
  have included:small⊆twos B rev:=Finset.filter_subset _ _
  have inj:Function.Injective (mate B):=Function.LeftInverse.injective (mate_mate B)
  have image:small.image (mate B)⊆ones B rev:=by
    intro x hx;obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨member,lo,hi⟩:=Finset.mem_filter.mp hj
    have pos:neg B rev j=true:=(Finset.mem_filter.mp member).2
    simp [ones,initial,inside B j lo hi,opposite_sign,pos]
  have few:small.card≤(ones B rev).card:=by
    simpa only [Finset.card_image_of_injective _ inj] using Finset.card_le_card image
  let zero:Index ms:=⟨0,by unfold legs;have:=positive (ms:=ms);omega⟩
  let last:Index ms:=⟨arcs ms-1,by unfold legs;have:=positive (ms:=ms);omega⟩
  have rim:(twos B rev)\small⊆{zero,last}:=by
    intro j hj;obtain ⟨hp,notinner⟩:=Finset.mem_sdiff.mp hj
    have lt:j.val<arcs ms:=(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    by_cases z:j.val=0
    · exact Finset.mem_insert.mpr (Or.inl (Fin.ext z))
    · have neq:j.val+1≥arcs ms:=by by_contra! no;exact notinner (Finset.mem_filter.mpr ⟨hp,by omega,no⟩)
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext (by change j.val=arcs ms-1;omega))))
  have both:({zero,last}:Finset (Index ms)).card≤2:=Finset.card_insert_le _ _ |>.trans (by simp)
  have twoEnds:= (Finset.card_le_card rim).trans both
  have sum:=Finset.card_sdiff_add_card_eq_card included
  have partition : (twos B rev).card+(ones B rev).card=arcs ms :=by
    rw [←initial_card (ms:=ms)]
    simpa only [twos,ones,Bool.not_eq_true',←Bool.not_eq_true] using
      Finset.filter_card_add_filter_neg_card_eq_card (s:=initial ms) (fun j=>neg B rev j=true)
  omega

def weight (B:Cut ms) (rev:Bool) (j:Index ms) : ℕ := if neg B rev j then 2 else 1
def D (B:Cut ms) (rev:Bool) := 3*arcs ms-∑j∈initial ms,weight B rev j

theorem sum_weights (B:Cut ms) (rev:Bool) :
    (∑j∈initial ms,weight B rev j)=arcs ms+(twos B rev).card := by
  have e (j:Index ms) : weight B rev j=1+(if neg B rev j=true then 1 else 0):=by cases h:neg B rev j <;> simp [weight,h]
  simp only [e,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_boole,smul_eq_mul,mul_one,initial_card,twos] <;> rfl

theorem dimension (B:Cut ms) (rev:Bool) : 3*arcs ms≤2*D B rev+2 := by
  unfold D;rw [sum_weights];have :=half_count B rev;omega

end MuThree.Application.OrdinaryCutWindow
