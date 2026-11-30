import CardinalityNineOneSeptNoSixBoard

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem septCheck2_0 : septChecked 2 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem septCheck2_1 : septChecked 2 1 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem septCheck2_2 : septChecked 2 2 := by decide +kernel

end UnionClosedBoundary.NineMask
