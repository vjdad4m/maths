import CardinalityBlockFiberFourCheck
namespace UnionClosedBoundary
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

theorem fourFiberSweep12 : fourFiberSweep 45056 1024=true := by decide +kernel
end UnionClosedBoundary
