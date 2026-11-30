import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape117 : OmissionShape := [(1,0), (1,0), (1,1), (1,4)]
def nineOuterRepairMask117 : ℕ := 13358706318482801804304213321334688183631926490862129722882541724254734565864360447277537975523307991224507517109297151205301531409481217291384450357192705
theorem nineOuterRepairMask117OK : binaryLPSlots 9 nineOuterRepairShape117 nineOuterRepairMask117 := by decide +kernel

end UnionClosedBoundary.FiniteMask
