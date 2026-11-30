import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape48 : OmissionShape := [(1,0), (1,1), (2,4)]
def nineOuterRepairMask48 : ℕ := 12726943442085097494019203811949276463082472234067378523767284066930281469870458150941222549900387195471466759836807682734204693212041432232225533828530305
theorem nineOuterRepairMask48OK : binaryLPSlots 9 nineOuterRepairShape48 nineOuterRepairMask48 := by decide +kernel

end UnionClosedBoundary.FiniteMask
