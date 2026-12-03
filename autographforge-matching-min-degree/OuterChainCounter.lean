import OuterChainSets
import ParametricClawFreeDistance

namespace OuterChainCounter
open SimpleGraph CompleteCycle ClawFreeChain
open MaximumMatchingAugment.NonplanarOrderRowsFurther

theorem diam_lower (m : ℕ) : 3*m+7≤(chain m).diam := by
  let a : Whole m := .inl 0
  let b : Whole m := .inr (tip m 0)
  have lo := height_bound m a b
  have a0 : chainMark m a=0 := rfl
  have b0 : chainMark m b=3*m+7 := by
    change 4+mark m (tip m 0)=3*m+7
    rw [tipMark]
    change 4+(3*m+3)=3*m+7
    omega
  rw [a0,b0] at lo
  have : Nonempty (Whole m) := ⟨a⟩
  have nt := (connected_iff_ediam_ne_top (G:=chain m)).mp (connected m)
  exact (show 3*m+7≤(chain m).dist a b by omega).trans (dist_le_diam nt)

theorem row5338_counterexamples (m : ℕ) (large : 2≤m) :
    (chain m).Connected ∧ (chain m).IsRegularOfDegree 3 ∧
      9*outerNumber (chain m)<2*triameter (chain m)+3 := by
  refine ⟨connected m,cubic m,?_⟩
  have b := OuterChainSets.chain_bound m
  have t := tri_lower m
  omega

theorem row5342_counterexamples (m : ℕ) (large : 2≤m) :
    (chain m).Connected ∧ (chain m).IsRegularOfDegree 3 ∧
      9*outerNumber (chain m)<4*(chain m).diam+5 := by
  refine ⟨connected m,cubic m,?_⟩
  have b := OuterChainSets.chain_bound m
  have d := diam_lower m
  omega

#print axioms row5338_counterexamples
#print axioms row5342_counterexamples
end OuterChainCounter
