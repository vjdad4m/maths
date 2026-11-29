import CardinalitySevenActions
import CardinalitySevenNormalize
import CardinalityPackedCheck

namespace UnionClosedBoundary.Search.Seven

open Finset

def packedInitial : Packed := {
  zero := (List.finRange 128).foldl
    (fun s m => if initialMask m == some false then s ||| 2 ^ m.val else s) 0
  one := 2 ^ 0 + 2 ^ 120 + 2 ^ 127
}

theorem packedInitial_view (m : Mask) : packedInitial.view m.val = initialMask m := by
  revert m
  decide +kernel

/-- Only the Boolean certificate replay remains to upgrade the exact bound
from six to seven used elements. The normalization and generated search
constraints do not assume any properties of the search program. -/
theorem cardinalityWeighted_seven_of_replay {V : Type*} [DecidableEq V]
    (checked : replayPacked (packedClash sys) packedInitial certificate = true)
    (F : Finset (Finset V))
    (hne : ∃ A ∈ F, A.Nonempty)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hU : (F.biUnion id).card ≤ 7) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  apply cardinalityWeighted_seven_of_no_model _ action_semantics F hne hu hU
  simpa only [packedInitial_view] using checkedPacked_unsat sys packedInitial certificate checked

#print axioms cardinalityWeighted_seven_of_replay

end UnionClosedBoundary.Search.Seven
