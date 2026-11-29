import CardinalityEightTwoSevenRanksCore
namespace UnionClosedBoundary.EightTwoSeven
open Finset EightOneSeven
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem v0 : searchClique (good ∅) 256 4 (board ∅ 5) = false := by decide +kernel
#print axioms v0
end UnionClosedBoundary.EightTwoSeven
