import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape12 : OmissionShape := [(1,2), (1,2), (3,0)]
def nineOuterRepairMask12 : ℕ := 11199292869120256317633842692119088580739302725228887558699101126481486448454076913310488786192289007341786603087890356993955893331751356097928930560835713
theorem nineOuterRepairMask12OK : binaryLPSlots 9 nineOuterRepairShape12 nineOuterRepairMask12 := by decide +kernel

end UnionClosedBoundary.FiniteMask
