import CardinalityNineOneSeptNoSixBoard

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem septCheck3_0 : septChecked 3 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem septCheck3_1 : septChecked 3 1 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem septCheck3_2 : septChecked 3 2 := by decide +kernel

end UnionClosedBoundary.NineMask
