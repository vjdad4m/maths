import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape42 : OmissionShape := [(1,1), (1,1), (2,3)]
def nineOuterRepairMask42 : ℕ := 11577368819389714398712593648709394551914913512330071409282888962085498232989500405720618515659480749785193767561760927081490799206402004149502458520979457
theorem nineOuterRepairMask42OK : binaryLPSlots 9 nineOuterRepairShape42 nineOuterRepairMask42 := by decide +kernel

end UnionClosedBoundary.FiniteMask
