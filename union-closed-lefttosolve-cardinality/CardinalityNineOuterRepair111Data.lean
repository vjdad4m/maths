import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape111 : OmissionShape := [(1,0), (1,0), (1,2), (1,3)]
def nineOuterRepairMask111 : ℕ := 13358514521362094464351137404313320966083900269996454698856830023196160700995728251831574115484752114950265203489981548144936649702875290833331183350712321
theorem nineOuterRepairMask111OK : binaryLPSlots 9 nineOuterRepairShape111 nineOuterRepairMask111 := by decide +kernel

end UnionClosedBoundary.FiniteMask
