import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape22 : OmissionShape := [(1,0), (1,3), (2,0), (2,0)]
def nineOuterRepairMask22 : ℕ := 12737417532821117534532125302180003186709270320242486508163224210129940118975612785603295510243694572036407924224086048600274981679077203397443988635000833
theorem nineOuterRepairMask22OK : binaryLPSlots 9 nineOuterRepairShape22 nineOuterRepairMask22 := by decide +kernel

end UnionClosedBoundary.FiniteMask
