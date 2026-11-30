import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape91 : OmissionShape := [(1,1), (1,1), (1,4)]
def nineOuterRepairMask91 : ℕ := 11577545476018428230396984878490063092475749357920993162602947490735895044128765589540580272454100299041160610825079115997515501467190518836562428076017665
theorem nineOuterRepairMask91OK : binaryLPSlots 9 nineOuterRepairShape91 nineOuterRepairMask91 := by decide +kernel

end UnionClosedBoundary.FiniteMask
