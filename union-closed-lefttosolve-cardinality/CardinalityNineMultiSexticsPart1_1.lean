import CardinalityNineMultiSexticsBoard

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
theorem certPair1_1_0 : checkedPairSextic true 1 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
theorem certPair1_1_1 : checkedPairSextic true 1 1 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
theorem certPair1_1_2 : checkedPairSextic true 1 2 := by decide +kernel

end UnionClosedBoundary.NineMask
