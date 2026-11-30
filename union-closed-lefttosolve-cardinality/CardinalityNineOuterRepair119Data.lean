import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape119 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (2,0), (2,0)]
def nineOuterRepairMask119 : ℕ := 13407807926820848549258032766993479225617699143782696595490421598858391441676871751578047876300948620374544148014913476664452602809850548109870336402057345
theorem nineOuterRepairMask119OK : binaryLPSlots 9 nineOuterRepairShape119 nineOuterRepairMask119 := by decide +kernel

end UnionClosedBoundary.FiniteMask
