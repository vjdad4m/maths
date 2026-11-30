import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape1 : OmissionShape := [(1,0), (1,0), (2,0), (2,0), (2,1)]
def nineOuterRepairMask1 : ℕ := 12572888738016132081727587387680215327411722316042192867887803455012948683202368656065515978858194084333733841220381318818053274543197515382177347814875137
theorem nineOuterRepairMask1OK : binaryLPSlots 9 nineOuterRepairShape1 nineOuterRepairMask1 := by decide +kernel

end UnionClosedBoundary.FiniteMask
