import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape18 : OmissionShape := [(1,0), (1,0), (3,0), (4,0)]
def nineOuterRepairMask18 : ℕ := 12569819981147413035590531906541939191409400043034340931590406116376508172574526373048241456336063509411784434447234639496493608567919544514105829564088321
theorem nineOuterRepairMask18OK : binaryLPSlots 9 nineOuterRepairShape18 nineOuterRepairMask18 := by decide +kernel

end UnionClosedBoundary.FiniteMask
