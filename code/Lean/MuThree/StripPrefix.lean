import MuThree.Strip

/-! Appendix A. The table below is compared with the support of the original
sixteen-step web, before the scalar correction and the gauge. The companion's
positive exponents correspond to negative exponents in the new paper. -/
namespace MuThree.Strip
open WebMu WebMu.Laurent WebMu.Revised

def letters (s : String) : WebMu.Word := s.toList.map (fun c => c.toNat - 'A'.toNat)

def exceptionalWords : List WebMu.Word :=
  ["AABACBBACBCC","AABACBCBCABC","AABBCCABCABC","ABCABABACBCC","ABCABACBCABC","ABCABCAABBCC"].map letters ++
  (List.range 4).flatMap (fun i => ["ACB","BAC"].map (fun s =>
    omegaWord.take (3*i) ++ letters s ++ omegaWord.drop (3*i+3)))

theorem fourteen_distinct : exceptionalWords.length=14 ∧ exceptionalWords.Nodup := by decide

def rawNegative (i : Nat) : Tensor :=
  (rawPrefix i).fold (fun out w p => accumulate out w (p.filter (fun e => 0 < e.1))) ∅

def listedNegative (i : Nat) : Tensor :=
  if i=5 then exceptionalWords.foldl (fun out w => accumulate out w (monomial 1))
      (singleton omegaWord (monomial 2))
  else if i=7 ∨ i=11 then singleton omegaWord (monomial 1)
  else ∅

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem negative_support_scan : ∀ i : Fin 27,
    sameEntries (rawNegative i) (listedNegative i) = true := by native_decide

theorem negative_support (i : Fin 27) (w : WebMu.Word) :
    (rawNegative i).getD w [] = (listedNegative i).getD w [] :=
  sameEntries_getD _ _ (negative_support_scan i) w

def rawOmegaRow (i : Nat) : Laurent :=
  match i with
  | 5 => [(-2,3),(0,5),(2,1)]
  | 7 | 11 => [(-3,1),(-1,4),(1,1)]
  | 15 | 19 => [(-2,1),(0,1)]
  | 21 => [(-1,1)]
  | _ => []

theorem six_raw_coordinates : ∀ i : Fin 27, (rawPrefix i).getD omegaWord [] = rawOmegaRow i := by
  native_decide

end MuThree.Strip
