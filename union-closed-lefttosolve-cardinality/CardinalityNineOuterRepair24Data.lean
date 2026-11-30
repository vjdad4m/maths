import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape24 : OmissionShape := [(1,0), (1,3), (3,1)]
def nineOuterRepairMask24 : ℕ := 12737417532821117534532125302019234375146764268413054080304389141364316886098968234293011472110521706887165663075332227590949016756757195173843662903713793
theorem nineOuterRepairMask24OK : binaryLPSlots 9 nineOuterRepairShape24 nineOuterRepairMask24 := by decide +kernel

end UnionClosedBoundary.FiniteMask
