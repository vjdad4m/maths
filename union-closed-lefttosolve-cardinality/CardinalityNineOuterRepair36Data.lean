import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape36 : OmissionShape := [(1,0), (1,2), (2,3)]
def nineOuterRepairMask36 : ℕ := 12737376616062913795074084503613744639557051895938989424935749299233817885776651099578844456009165196863041720028760436205510509133708257540725446860136449
theorem nineOuterRepairMask36OK : binaryLPSlots 9 nineOuterRepairShape36 nineOuterRepairMask36 := by decide +kernel

end UnionClosedBoundary.FiniteMask
