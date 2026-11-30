import CardinalityNineMultiSexticsBoard

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
theorem certPair0_1_0 : checkedPairSextic false 1 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
theorem certPair0_1_1 : checkedPairSextic false 1 1 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
theorem certPair0_1_2 : checkedPairSextic false 1 2 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
theorem certPair0_1_3 : checkedPairSextic false 1 3 := by decide +kernel

end UnionClosedBoundary.NineMask
