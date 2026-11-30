import CardinalityNineOuterRepair45Data
import CardinalityNineOuterRepair45C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes45 : NineOuterRoutes := [
  (499,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(0,[2, 3, 0, 1, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases45 : Array (NineOuterCase nineOuterRepairShape45) := #[nineOuterRepairCase45_0]

def nineOuterRepairBoard45 : NineOuterBoard where
  s := nineOuterRepairShape45
  cases := nineOuterRepairCases45
  routes := nineOuterRepairRoutes45
  checked := by decide +kernel

#print axioms nineOuterRepairBoard45
end UnionClosedBoundary.FiniteMask
