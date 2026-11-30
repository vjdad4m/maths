import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape52 : OmissionShape := [(1,0), (1,0), (2,5)]
def nineOuterRepairMask52 : ℕ := 12572888784843030191035948052434644934476504220995926107635510244627648404146777977866292021005215086346595450056563272134642849450952009349362124495257601
theorem nineOuterRepairMask52OK : binaryLPSlots 9 nineOuterRepairShape52 nineOuterRepairMask52 := by decide +kernel

end UnionClosedBoundary.FiniteMask
