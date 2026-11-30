import CardinalityNineMultiSexticsBoard

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
theorem certPair0_2_0 : checkedPairSextic false 2 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
theorem certPair0_2_1 : checkedPairSextic false 2 1 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
theorem certPair0_2_2 : checkedPairSextic false 2 2 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
theorem certPair0_2_3 : checkedPairSextic false 2 3 := by decide +kernel

end UnionClosedBoundary.NineMask
