import CardinalityNineMultiSexticsBoard

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
theorem certPair1_2_0 : checkedPairSextic true 2 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
theorem certPair1_2_1 : checkedPairSextic true 2 1 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
theorem certPair1_2_2 : checkedPairSextic true 2 2 := by decide +kernel

end UnionClosedBoundary.NineMask
