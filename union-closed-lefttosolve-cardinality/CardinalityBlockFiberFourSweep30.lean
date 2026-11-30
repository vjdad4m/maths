import CardinalityBlockFiberFourCheck
namespace UnionClosedBoundary
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

theorem fourFiberSweep30 : fourFiberSweep 63488 1024=true := by decide +kernel
end UnionClosedBoundary
