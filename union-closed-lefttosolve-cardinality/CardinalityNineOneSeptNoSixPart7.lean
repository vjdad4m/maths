import CardinalityNineOneSeptNoSixBoard

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem septCheck7_0 : septChecked 7 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem septCheck7_1 : septChecked 7 1 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem septCheck7_2 : septChecked 7 2 := by decide +kernel

end UnionClosedBoundary.NineMask
