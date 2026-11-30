import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape96 : OmissionShape := [(1,0), (1,0), (1,0), (1,1), (2,0), (2,0)]
def nineOuterRepairMask96 : ℕ := 13407604139075483921285168176326315755558295374664340448597955775716957901804382021294007939053947206457949591174941158111636854629773996355823785472426113
theorem nineOuterRepairMask96OK : binaryLPSlots 9 nineOuterRepairShape96 nineOuterRepairMask96 := by decide +kernel

end UnionClosedBoundary.FiniteMask
