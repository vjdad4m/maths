import CardinalityBlockFiberFourCheck
namespace UnionClosedBoundary
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

theorem fourFiberSweep15 : fourFiberSweep 48128 1024=true := by decide +kernel
end UnionClosedBoundary
