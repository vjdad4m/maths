import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape102 : OmissionShape := [(1,0), (1,0), (1,1), (1,1), (2,1)]
def nineOuterRepairMask102 : ℕ := 13358706318482801804304202271440418178141072551745665644638038959273660403290289833511698538942249531340266474193935633502309364418334893125521530035431425
theorem nineOuterRepairMask102OK : binaryLPSlots 9 nineOuterRepairShape102 nineOuterRepairMask102 := by decide +kernel

end UnionClosedBoundary.FiniteMask
