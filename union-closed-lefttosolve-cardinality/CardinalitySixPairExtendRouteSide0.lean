import CardinalitySixPairExtendRouteData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 45000
set_option maxHeartbeats 19500000
set_option synthInstance.maxSize 256

theorem sixPairExtendSideRoute0 : ∀ R∈sixPairWingChoices true,
    sixPairExtendHasRoute (sixPairBase ∪ (∅ : Finset ℕ) ∪ R) := by
  decide +kernel

end UnionClosedBoundary.FiniteMask
