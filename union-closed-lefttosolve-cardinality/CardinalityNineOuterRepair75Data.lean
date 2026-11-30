import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape75 : OmissionShape := [(1,0), (1,0), (1,2), (3,1)]
def nineOuterRepairMask75 : ℕ := 13358514518251822930807003304454701267905211310619709687795755929540390857796402505563493408837051810968086434399162241467488996489876634815387135063361537
theorem nineOuterRepairMask75OK : binaryLPSlots 9 nineOuterRepairShape75 nineOuterRepairMask75 := by decide +kernel

end UnionClosedBoundary.FiniteMask
