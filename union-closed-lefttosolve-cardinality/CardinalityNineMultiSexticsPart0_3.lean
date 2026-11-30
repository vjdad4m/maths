import CardinalityNineMultiSexticsBoard

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
theorem certPair0_3_0 : checkedPairSextic false 3 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
theorem certPair0_3_1 : checkedPairSextic false 3 1 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
theorem certPair0_3_2 : checkedPairSextic false 3 2 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
theorem certPair0_3_3 : checkedPairSextic false 3 3 := by decide +kernel

end UnionClosedBoundary.NineMask
