import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape11 : OmissionShape := [(1,2), (1,2), (2,1)]
def nineOuterRepairMask11 : ℕ := 11199292869120256317633842692119088580739302725228887558700885276769009001013434872779748871818758137692748620868656667629588012373514357658347478320152705
theorem nineOuterRepairMask11OK : binaryLPSlots 9 nineOuterRepairShape11 nineOuterRepairMask11 := by decide +kernel

end UnionClosedBoundary.FiniteMask
