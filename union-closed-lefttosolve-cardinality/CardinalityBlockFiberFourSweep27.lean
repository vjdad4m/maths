import CardinalityBlockFiberFourCheck
namespace UnionClosedBoundary
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

theorem fourFiberSweep27 : fourFiberSweep 60416 1024=true := by decide +kernel
end UnionClosedBoundary
