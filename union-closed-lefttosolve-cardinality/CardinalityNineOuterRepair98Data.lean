import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape98 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (2,0), (2,1)]
def nineOuterRepairMask98 : ℕ := 13407603343029651224082945886447366552468102220841674552062927335843683865458221204519284791444138566036518923251950253691784950401907291102681521927022721
theorem nineOuterRepairMask98OK : binaryLPSlots 9 nineOuterRepairShape98 nineOuterRepairMask98 := by decide +kernel

end UnionClosedBoundary.FiniteMask
