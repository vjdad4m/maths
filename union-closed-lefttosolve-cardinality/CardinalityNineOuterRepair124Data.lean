import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape124 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,2), (2,0)]
def nineOuterRepairMask124 : ℕ := 13407807926820896182633840569931369785042158202061801051918201218615504624431456581641889493797945800342175442186504671694837513325733763992189655465388161
theorem nineOuterRepairMask124OK : binaryLPSlots 9 nineOuterRepairShape124 nineOuterRepairMask124 := by decide +kernel

end UnionClosedBoundary.FiniteMask
