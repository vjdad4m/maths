import CardinalityBlockFiberFourCheck
namespace UnionClosedBoundary
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

theorem fourFiberSweep6 : fourFiberSweep 38912 1024=true := by decide +kernel
end UnionClosedBoundary
