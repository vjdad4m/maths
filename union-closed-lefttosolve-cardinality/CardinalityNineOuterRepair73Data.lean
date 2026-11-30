import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape73 : OmissionShape := [(1,0), (1,0), (1,0), (2,0), (4,0)]
def nineOuterRepairMask73 : ℕ := 13355434476262139160231832965363898138301307513748230720659472250917250593800865582963975107367745242366070316996312525676295245046446201876093149930061953
theorem nineOuterRepairMask73OK : binaryLPSlots 9 nineOuterRepairShape73 nineOuterRepairMask73 := by decide +kernel

end UnionClosedBoundary.FiniteMask
