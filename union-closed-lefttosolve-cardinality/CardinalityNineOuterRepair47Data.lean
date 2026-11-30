import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape47 : OmissionShape := [(1,3), (1,4)]
def nineOuterRepairMask47 : ℕ := 11173275567368117848816387198377384574198169985684410823628392217885765605239939214157247456967448553553586752308903053385240568630467858132949410852683777
theorem nineOuterRepairMask47OK : binaryLPSlots 9 nineOuterRepairShape47 nineOuterRepairMask47 := by decide +kernel

end UnionClosedBoundary.FiniteMask
