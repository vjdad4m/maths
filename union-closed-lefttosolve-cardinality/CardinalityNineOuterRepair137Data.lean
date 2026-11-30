import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape137 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (1,3)]
def nineOuterRepairMask137 : ℕ := 13407807929942597098847186274079469564861541641652464198261439701005329120052609236967000988232377983506704586291410801888557561365631526892553247528642689
theorem nineOuterRepairMask137OK : binaryLPSlots 9 nineOuterRepairShape137 nineOuterRepairMask137 := by decide +kernel

end UnionClosedBoundary.FiniteMask
