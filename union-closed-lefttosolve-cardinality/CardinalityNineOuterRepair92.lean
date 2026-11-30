import CardinalityNineOuterRepair92Data
import CardinalityNineOuterRepair92C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes92 : NineOuterRoutes := [
  (487,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(1,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(1,[1, 2, 0, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases92 : Array (NineOuterCase nineOuterRepairShape92) := #[nineOuterRepairCase92_0, nineOuterRepairCase92_1]

def nineOuterRepairBoard92 : NineOuterBoard where
  s := nineOuterRepairShape92
  cases := nineOuterRepairCases92
  routes := nineOuterRepairRoutes92
  checked := by decide +kernel

#print axioms nineOuterRepairBoard92
end UnionClosedBoundary.FiniteMask
