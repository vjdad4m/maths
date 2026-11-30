import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape116 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (5,0)]
def nineOuterRepairMask116 : ℕ := 13407603343029603590707149173849794402532352280464515686174218738011258021711271684642194093786133058680209927768728078349315806733412452109367815973169281
theorem nineOuterRepairMask116OK : binaryLPSlots 9 nineOuterRepairShape116 nineOuterRepairMask116 := by decide +kernel

end UnionClosedBoundary.FiniteMask
