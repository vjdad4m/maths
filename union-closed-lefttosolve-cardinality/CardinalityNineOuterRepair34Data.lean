import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape34 : OmissionShape := [(1,0), (1,0), (2,0), (4,1)]
def nineOuterRepairMask34 : ℕ := 12572888738016087413853785801158756618717108558723534164855979439146743910743271972601565796630617385420588385083934277976246785410801298999015031552663553
theorem nineOuterRepairMask34OK : binaryLPSlots 9 nineOuterRepairShape34 nineOuterRepairMask34 := by decide +kernel

end UnionClosedBoundary.FiniteMask
