import CardinalityNineOneSeptNoSixBoard

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem septCheck5_0 : septChecked 5 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem septCheck5_1 : septChecked 5 1 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem septCheck5_2 : septChecked 5 2 := by decide +kernel

end UnionClosedBoundary.NineMask
