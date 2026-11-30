import CardinalityNineOuterRepair73Data
import CardinalityNineOuterRepair73C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes73 : NineOuterRoutes := [
  (487,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(1,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(1,[1, 2, 0, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases73 : Array (NineOuterCase nineOuterRepairShape73) := #[nineOuterRepairCase73_0, nineOuterRepairCase73_1]

def nineOuterRepairBoard73 : NineOuterBoard where
  s := nineOuterRepairShape73
  cases := nineOuterRepairCases73
  routes := nineOuterRepairRoutes73
  checked := by decide +kernel

#print axioms nineOuterRepairBoard73
end UnionClosedBoundary.FiniteMask
