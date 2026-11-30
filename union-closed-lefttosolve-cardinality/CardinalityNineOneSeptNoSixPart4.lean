import CardinalityNineOneSeptNoSixBoard

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem septCheck4_0 : septChecked 4 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem septCheck4_1 : septChecked 4 1 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem septCheck4_2 : septChecked 4 2 := by decide +kernel

end UnionClosedBoundary.NineMask
