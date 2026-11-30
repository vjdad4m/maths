import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape32 : OmissionShape := [(1,0), (1,0), (2,0), (2,3)]
def nineOuterRepairMask32 : ℕ := 12572888738016132081727587387680217748822611109268518510546878097987389490597423676916231988774774987960388149020605969692383312959041465500988099522519041
theorem nineOuterRepairMask32OK : binaryLPSlots 9 nineOuterRepairShape32 nineOuterRepairMask32 := by decide +kernel

end UnionClosedBoundary.FiniteMask
