import CardinalitySixPairExtendRouteData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 45000
set_option maxHeartbeats 19500000
set_option synthInstance.maxSize 256

theorem sixPairExtendSideRoute18 : ∀ R∈sixPairWingChoices true,
    sixPairExtendHasRoute (sixPairBase ∪ ({8, 9, 10, 11, 12, 13, 14} : Finset ℕ) ∪ R) := by
  decide +kernel

end UnionClosedBoundary.FiniteMask
