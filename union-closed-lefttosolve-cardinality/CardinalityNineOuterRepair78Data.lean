import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape78 : OmissionShape := [(1,0), (1,0), (1,3), (3,0)]
def nineOuterRepairMask78 : ℕ := 13358514518435455198429894687224465405507790281082097547108187093667650599946424218847123919828736993127866091018814348280864345207122303704182870539503617
theorem nineOuterRepairMask78OK : binaryLPSlots 9 nineOuterRepairShape78 nineOuterRepairMask78 := by decide +kernel

end UnionClosedBoundary.FiniteMask
