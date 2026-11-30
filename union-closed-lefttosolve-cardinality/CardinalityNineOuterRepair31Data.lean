import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape31 : OmissionShape := [(1,2), (1,3), (2,0)]
def nineOuterRepairMask31 : ℕ := 11199292869120256317636205042745089408771596962929041686212161373392635550863225837013409576317319744549784329169673399082902167888390082080601623666622593
theorem nineOuterRepairMask31OK : binaryLPSlots 9 nineOuterRepairShape31 nineOuterRepairMask31 := by decide +kernel

end UnionClosedBoundary.FiniteMask
