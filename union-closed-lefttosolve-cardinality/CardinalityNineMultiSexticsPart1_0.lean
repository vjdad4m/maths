import CardinalityNineMultiSexticsBoard

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
theorem certPair1_0_0 : checkedPairSextic true 0 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
theorem certPair1_0_1 : checkedPairSextic true 0 1 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
theorem certPair1_0_2 : checkedPairSextic true 0 2 := by decide +kernel

end UnionClosedBoundary.NineMask
