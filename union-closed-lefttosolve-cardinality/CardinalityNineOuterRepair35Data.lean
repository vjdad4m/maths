import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape35 : OmissionShape := [(1,0), (1,0), (2,0), (5,0)]
def nineOuterRepairMask35 : ℕ := 12572888738016087413853785801158756618717108558723534164855979439146743903628079673146960220243027498606733823316200260241965406314211676880769041437876225
theorem nineOuterRepairMask35OK : binaryLPSlots 9 nineOuterRepairShape35 nineOuterRepairMask35 := by decide +kernel

end UnionClosedBoundary.FiniteMask
